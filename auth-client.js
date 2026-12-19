'use strict';
// The API origin and matching Content Security Policy are fixed at build
// time. Credentials never come from a URL or a persisted browser store.
window.StudioAuth=(()=>{
  const base=document.querySelector('meta[name="studio-api"]')?.content||'';
  const configured=/^https:\/\/[a-z0-9-]+\.supabase\.co\/functions\/v1\/studio$/.test(base);
  const secure=location.protocol==='https:'&&window.top===window.self;
  let ticket='',token='',ticketExpiry=0,tokenExpiry=0,gate=null,active=null;
  let generation=0,expiryTimer;
  const pending=new Set();
  const fail=(status,code,message)=>Object.assign(new Error(message),{status,code});
  const ended=()=>fail(401,'EXPIRED','登录已过期，请重新登录。');
  function member(raw){
    if(!raw||typeof raw.id!=='string'||typeof raw.name!=='string'||!raw.id||!raw.name)
      throw fail(502,'RESPONSE','无法读取成员资料，请稍后重试。');
    const role=raw.role||'member';
    const roles=Object.freeze(role==='first'?[1]:role==='second'?[2]:[]);
    return Object.freeze({id:raw.id,name:raw.name,role,roles})
  }
  async function call(path,bearer,{body,method,signal,keepalive=false}={}){
    if(!configured||!secure)throw fail(0,'UNAVAILABLE','协作服务尚未连接。');
    if(!/^\/(auth|api)\//.test(path)||path.includes('..')||/[\\#]/.test(path))
      throw fail(400,'PATH','请求地址无效。');
    const url=new URL(base+path);
    if(!url.href.startsWith(base+'/'))throw fail(400,'PATH','请求地址无效。');
    const headers={Accept:'application/json'};
    if(bearer)headers.Authorization='Bearer '+bearer;
    if(body!==undefined){
      headers['Content-Type']='application/json';
      if(typeof body!=='string')body=JSON.stringify(body)
    }
    const ctrl=new AbortController();
    const cancel=()=>ctrl.abort();
    if(signal?.aborted)cancel();
    signal?.addEventListener('abort',cancel,{once:true});
    if(!keepalive)pending.add(ctrl);
    const timer=setTimeout(cancel,30000);
    try{
      const response=await fetch(url,{
        method:method||(body===undefined?'GET':'POST'),headers,body,signal:ctrl.signal,
        mode:'cors',credentials:'omit',redirect:'error',referrerPolicy:'no-referrer',
        cache:'no-store',keepalive
      });
      let data=null;
      if(response.status!==204)try{data=await response.json()}catch{}
      if(!response.ok){
        const code=typeof data?.code==='string'?data.code:'REQUEST';
        const message=response.status===409?'内容已更新，请重新核对。':
          response.status===429?'尝试次数过多，请稍后重试。':
          response.status===403?'当前身份无此操作权限。':'请求未完成，请重试。';
        throw fail(response.status,code,message)
      }
      if(data===null&&response.status!==204)throw fail(502,'RESPONSE','服务返回异常，请重试。');
      return data
    }catch(error){
      if(Number.isInteger(error.status))throw error;
      throw fail(0,ctrl.signal.aborted?'CANCELLED':'NETWORK','暂时无法连接协作服务，请重试。')
    }finally{
      clearTimeout(timer);pending.delete(ctrl);signal?.removeEventListener('abort',cancel)
    }
  }
  function revoke(value){
    return value?call('/auth/logout',value,{method:'POST',keepalive:true}).catch(()=>null):Promise.resolve()
  }
  function schedule(){
    clearTimeout(expiryTimer);
    const at=active?tokenExpiry:ticketExpiry;
    if(at)expiryTimer=setTimeout(checkExpiry,Math.max(0,Math.min(2147483647,at-Date.now())))
  }
  function checkExpiry(){
    if(!gate)return;
    if(Date.now()>=(active?tokenExpiry:ticketExpiry))expire();
    else schedule()
  }
  function logout({switchUser=false}={}){
    generation++;
    const previous=token;
    const retain=switchUser&&ticket&&ticketExpiry>Date.now();
    const previousGate=retain?'':ticket;
    token='';active=null;tokenExpiry=0;
    if(!retain){ticket='';gate=null;ticketExpiry=0}
    for(const ctrl of pending)ctrl.abort();
    schedule();
    return Promise.all([revoke(previous),revoke(previousGate)])
  }
  function expire(){
    logout();
    window.dispatchEvent(new Event('studio:session-expired'))
  }
  function requireGate(handle){
    if(!handle||gate!==handle||active||!ticket||ticketExpiry<=Date.now())throw ended()
  }
  async function gateCall(handle,path,body){
    requireGate(handle);
    const id=generation;
    const data=await call(path,ticket,{body});
    if(id!==generation||handle!==gate||active){
      if(path==='/auth/login')revoke(data?.token);
      throw ended()
    }
    return data
  }
  async function open(pin){
    if(typeof pin!=='string'||!/^\d{4}$/.test(pin))throw fail(400,'FORMAT','请输入四位数字。');
    if(gate||active)throw fail(409,'ACTIVE','请先退出原会话。');
    const id=++generation;
    const data=await call('/auth/unlock','',{body:{pin}});
    if(id!==generation){revoke(data?.ticket);throw ended()}
    if(!data?.ticket||!Number.isFinite(data.expiresAt)||data.expiresAt<=Date.now())throw ended();
    ticket=data.ticket;ticketExpiry=data.expiresAt;
    const handle=Object.freeze({
      async members(){
        const result=await gateCall(handle,'/auth/members');
        return result.members.map(member)
      },
      async create(name,password){
        const result=await gateCall(handle,'/auth/register',{name,password});
        return member(result.member)
      },
      async login(id,password){
        const result=await gateCall(handle,'/auth/login',{id,password});
        const user=member(result.member);
        if(user.id!==id||!result.token||!Number.isFinite(result.expiresAt)||result.expiresAt<=Date.now()){
          revoke(result.token);throw ended()
        }
        token=result.token;tokenExpiry=result.expiresAt;
        const session=Object.freeze({user,request(path,options){
          return active===session?request(path,options):Promise.reject(ended())
        },logout(options){
          return active===session?logout(options):Promise.resolve()
        }});
        active=session;schedule();
        return session
      },
      logout(){return gate===handle?logout():Promise.resolve()},
      get valid(){return gate===handle&&ticketExpiry>Date.now()}
    });
    gate=handle;schedule();
    return gate
  }
  async function session(){
    if(!active||tokenExpiry<=Date.now())throw ended();
    return active.user
  }
  async function request(path,options){
    if(typeof path!=='string'||!path.startsWith('/api/'))throw fail(400,'PATH','请求地址无效。');
    const current=active;
    if(!current||!token)throw ended();
    if(tokenExpiry<=Date.now()){expire();throw ended()}
    try{
      const response=await call(path,token,options);
      if(current!==active)throw ended();
      return response
    }catch(error){
      if(current===active&&error.status===401)expire();
      throw error
    }
  }
  document.addEventListener('visibilitychange',checkExpiry);
  return Object.freeze({configured,secure,open,session,request,logout})
})();
