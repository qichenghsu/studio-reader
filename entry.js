'use strict';
(()=>{
  const $=id=>document.getElementById(id);
  const auth=window.StudioAuth;
  const panes=['unlockForm','identities','createForm','loginForm'];
  let gate=null,chosen=null,people=[],cleanup=null,revision=0,working=false;

  function message(field,text){
    const status=$(field.getAttribute('aria-describedby'))||field.form?.querySelector('[role=status]');
    if(status)status.textContent=text;
    if(text){field.setAttribute('aria-invalid','true');field.focus()}
    else field.removeAttribute('aria-invalid')
  }
  function busy(value){
    working=value;
    for(const field of document.querySelectorAll('#gate input,#gate button'))field.disabled=value;
    $('gate').setAttribute('aria-busy',String(value))
  }
  function resetFields(){
    for(const form of document.forms)form.reset();
    for(const field of document.querySelectorAll('#gate input')){
      field.value='';field.removeAttribute('aria-invalid')
    }
    for(const node of document.querySelectorAll('#gate [role=status]'))node.textContent=''
  }
  function show(id,focus){
    resetFields();busy(false);
    $('reader').hidden=true;$('gate').hidden=false;
    for(const name of panes)$(name).hidden=name!==id;
    if(focus)$(focus).focus()
  }
  function clearWorkspace(){
    $('reader').hidden=true;
    $('switchMember').disabled=$('lockReader').disabled=false;
    const destroy=cleanup;cleanup=null;
    try{destroy?.()}catch{}
    $('workspace').replaceChildren();
    $('signedIn').replaceChildren()
  }
  function lock(note=''){
    revision++;
    clearWorkspace();
    gate=chosen=null;people=[];
    $('memberList').replaceChildren();$('chosen').replaceChildren();
    $('createdHint').hidden=true;
    show('unlockForm');
    const reason=!auth?.secure?'请在浏览器中直接打开 HTTPS 链接。':
      !auth.configured||!window.StudioWorkspace?.mount?'协作服务尚未连接，请稍后重试。':'';
    $('status').textContent=reason||note;
    if(reason)busy(true)
  }
  function exit(){
    const operation=auth?.logout();
    lock();
    return operation
  }
  function badge(person){
    const avatar=document.createElement('span'),name=document.createElement('span');
    const i=people.findIndex(m=>m.id===person.id);
    avatar.className='avatar tone-'+(Math.max(0,i)%4);
    avatar.setAttribute('aria-hidden','true');
    avatar.textContent=Array.from(person.name)[0];
    name.className='name';name.textContent=person.name;
    return [avatar,name]
  }
  function choose(person,created=false){
    if(!gate||working)return;
    chosen=person;
    show('loginForm');
    $('chosen').replaceChildren(...badge(person));
    $('loginName').value=person.name;
    $('createdHint').hidden=!created;
    $('password').focus()
  }
  function list(){
    chosen=null;
    $('chosen').replaceChildren();
    show('identities','identityHeading');
    $('memberList').replaceChildren(...people.map(person=>{
      const button=document.createElement('button');
      button.className='identity';button.type='button';
      button.append(...badge(person));
      button.onclick=()=>choose(person);
      return button
    }))
  }
  function errorText(err,fallback){
    if(err?.status===429)return '尝试次数过多，请稍后再试。';
    if(!err?.status||err.status>=500)return '暂时无法连接协作服务，请重试。';
    return fallback
  }
  function begin(){
    busy(true);
    return ++revision
  }
  function expired(){
    exit();
    $('status').textContent='登录已过期，请重新输入共享密码。'
  }
  const digits=text=>text.replace(/[０-９]/g,c=>String.fromCharCode(c.charCodeAt(0)-65248));
  const fourDigits=text=>/^[0-9]{4}$/.test(text);
  const personalPrompt='个人密码须为四位半角数字。';
  for(const field of [$('pin'),$('newPassword'),$('password')])field.addEventListener('paste',event=>{
    if(!event.clipboardData)return;
    const raw=event.clipboardData.getData('text');
    const shared=field.id==='pin';
    const text=shared?digits(raw.trim()):raw;
    event.preventDefault();
    const value=text.length===4?text:
      field.value.slice(0,field.selectionStart)+text+field.value.slice(field.selectionEnd);
    if(!/^[0-9]{1,4}$/.test(value)){
      field.value='';message(field,shared?'请输入四位数字。':personalPrompt);return
    }
    field.value=value;message(field,'')
  });
  $('gate').addEventListener('input',event=>{
    if(event.target.tagName==='INPUT')message(event.target,'')
  });
  $('unlockForm').onsubmit=async event=>{
    event.preventDefault();
    if(working||gate||$('unlockForm').hidden)return;
    const field=$('pin');
    field.value=digits(field.value);
    if(!fourDigits(field.value)){message(field,'请输入四位数字。');return}
    const turn=begin();
    $('openReader').textContent='正在打开…';
    try{
      const pending=auth.open(field.value);
      field.value='';
      const next=await pending;
      if(turn!==revision)return;
      gate=next;
      const members=await gate.members();
      if(turn!==revision)return;
      people=members;list()
    }catch(err){
      if(turn!==revision)return;
      const fallback=gate?'无法载入成员，请重新打开。':'共享密码不正确，请重试。';
      if(gate)auth.logout();
      gate=null;busy(false);field.value='';message(field,errorText(err,fallback))
    }finally{$('openReader').textContent='打开'}
  };
  $('newMember').onclick=()=>{
    if(gate&&!working)show('createForm','newName')
  };
  for(const back of document.querySelectorAll('.back'))back.onclick=()=>{if(gate&&!working)list()};
  $('createForm').onsubmit=async event=>{
    event.preventDefault();
    if(working||!gate||$('createForm').hidden)return;
    const name=$('newName'),password=$('newPassword');
    if(!name.value||Array.from(name.value).length>24||/[\s\p{C}]/u.test(name.value)){
      message(name,'姓名限 1 至 24 个字符，请勿使用空格。');return
    }
    if(!fourDigits(password.value)){
      message(password,personalPrompt);return
    }
    const turn=begin();
    try{
      const pending=gate.create(name.value,password.value);
      password.value='';
      const next=await pending;
      if(turn!==revision)return;
      people=[...people.filter(p=>p.id!==next.id),next];
      busy(false);choose(next,true)
    }catch(err){
      if(turn!==revision)return;
      if(err.status===401||err.code==='EXPIRED'){expired();return}
      busy(false);password.value='';
      const weak=err.code==='WEAK_PASSWORD';
      message(weak?password:name,errorText(err,weak?personalPrompt:
        err.status===409?'这个姓名已被使用，请换一个。':'无法创建身份，请检查姓名和密码。'))
    }
  };
  $('loginForm').onsubmit=async event=>{
    event.preventDefault();
    if(working||!gate||!chosen||$('loginForm').hidden)return;
    const field=$('password');
    if(!fourDigits(field.value)){message(field,personalPrompt);return}
    const turn=begin();
    let signedIn=false;
    try{
      const pending=gate.login(chosen.id,field.value);
      field.value='';
      const session=await pending;
      if(turn!==revision)return;
      signedIn=true;
      $('signedIn').replaceChildren(...badge(session.user));
      $('gate').hidden=true;
      $('reader').hidden=false;
      resetFields();
      $('chosen').replaceChildren();$('memberList').replaceChildren();
      people=[];chosen=null;
      const dispose=await window.StudioWorkspace.mount($('workspace'),session);
      if(turn!==revision){dispose?.();return}
      cleanup=dispose;
      busy(false)
    }catch(err){
      if(turn!==revision)return;
      if(signedIn){exit();$('status').textContent='校订台载入失败，请重新打开。';return}
      if(!gate.valid||['EXPIRED','TICKET_EXPIRED','INVALID_TICKET'].includes(err.code)){expired();return}
      busy(false);field.value='';message(field,errorText(err,'个人密码不正确，请重试。'))
    }
  };
  async function beforeLeaving(){
    if($('lockReader').disabled)return false;
    if(!cleanup?.beforeLogout)return true;
    const turn=revision;
    $('switchMember').disabled=$('lockReader').disabled=true;
    $('workspace').inert=true;
    let saved=false;
    try{saved=await cleanup.beforeLogout()}catch{}
    $('workspace').inert=false;
    $('switchMember').disabled=$('lockReader').disabled=false;
    return turn===revision&&(saved||window.confirm('有修改尚未同步。选择“确定”放弃这些修改并退出，选择“取消”返回校订台重试。'))
  }
  $('switchMember').onclick=async()=>{
    if(!gate||$('reader').hidden)return;
    if(!await beforeLeaving()||!gate||$('reader').hidden)return;
    const turn=begin();
    auth.logout({switchUser:true});
    clearWorkspace();
    if(!gate.valid){expired();return}
    show('identities');
    $('membersStatus').textContent='正在读取成员…';
    $('newMember').disabled=true;
    try{
      const members=await gate.members();
      if(turn!==revision)return;
      people=members;list()
    }catch(err){
      if(turn!==revision)return;
      exit();$('status').textContent=errorText(err,'请重新输入共享密码。')
    }
  };
  $('leaveTeam').onclick=exit;
  $('lockReader').onclick=async()=>{if(await beforeLeaving())exit()};
  window.addEventListener('studio:session-expired',()=>lock('登录已过期，请重新输入共享密码。'));
  window.addEventListener('pagehide',exit);
  window.addEventListener('pageshow',e=>{if(e.persisted)exit()});
  lock()
})();
