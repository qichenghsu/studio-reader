'use strict';
(()=>{
  const $=id=>document.getElementById(id);
  const auth=window.StudioAuth;
  const panes=['unlockForm','identities','createForm','loginForm'];
  let gate=null,chosen=null,cleanup=null,revision=0,working=false;
  const account=$('studioAccount'),menu=$('accountMenu'),warning=$('leaveWarning');
  let toolbarObserver;

  // A single account trigger lives in the same-origin toolbar. Keep it in
  // the parent while the workspace loads or displays an error.
  function dockAccount(){
    const frame=$('workspace').querySelector('iframe');
    if(!frame)return;
    function bind(){
      if(!frame.isConnected||$('reader').hidden)return;
      toolbarObserver?.disconnect();
      const doc=frame.contentDocument;
      const tools=doc?.querySelector('header .tools'),work=doc?.getElementById('workspace');
      if(!tools||!work)return;
      function place(){
        if(work.hidden)$('reader').prepend(account);
        else tools.append(account)
      }
      toolbarObserver=new MutationObserver(place);
      toolbarObserver.observe(work,{attributes:true,attributeFilter:['hidden']});
      place()
    }
    frame.addEventListener('load',bind);
    bind()
  }
  function closeMenu(focus=true){
    if(!menu.open)return;
    if(menu.close)menu.close();else menu.removeAttribute('open');
    account.setAttribute('aria-expanded','false');
    if(focus)account.focus()
  }
  function openMenu(last=false){
    if(account.disabled||$('reader').hidden||menu.open)return;
    const bounds=account.getBoundingClientRect();
    menu.style.top=Math.max(8,bounds.bottom+6)+'px';
    menu.style.right=Math.max(8,Math.min(innerWidth-224,innerWidth-bounds.right))+'px';
    account.setAttribute('aria-expanded','true');
    if(menu.showModal)menu.showModal();else menu.setAttribute('open','');
    $(last?'lockReader':'switchMember').focus()
  }
  account.onclick=()=>openMenu();
  account.onkeydown=e=>{
    if(e.key==='ArrowDown'||e.key==='ArrowUp'){
      e.preventDefault();openMenu(e.key==='ArrowUp')
    }
  };
  menu.oncancel=e=>{e.preventDefault();closeMenu()};
  menu.onclick=e=>{if(e.target===menu)closeMenu()};
  menu.onkeydown=e=>{
    if(e.key==='Escape'||e.key==='Tab'){e.preventDefault();closeMenu();return}
    if(['ArrowUp','ArrowDown','Home','End'].includes(e.key)){
      e.preventDefault();
      const first=e.key==='Home'||(e.key!=='End'&&document.activeElement===$('lockReader'));
      $(first?'switchMember':'lockReader').focus()
    }
  };
  function confirmDiscard(){
    if(!warning.showModal)return window.confirm('有修改尚未同步。选择“确定”放弃这些修改并退出，选择“取消”返回校订台重试。');
    return new Promise(resolve=>{
      warning.returnValue='';
      warning.addEventListener('close',()=>resolve(warning.returnValue==='discard'),{once:true});
      warning.showModal()
    })
  }
  $('stay').onclick=()=>warning.close();
  $('discard').onclick=()=>warning.close('discard');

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
    toolbarObserver?.disconnect();toolbarObserver=null;
    closeMenu(false);
    if(warning.open)warning.close();
    $('reader').prepend(account);
    account.textContent='';account.removeAttribute('aria-label');account.removeAttribute('title');
    $('reader').hidden=true;
    account.disabled=$('switchMember').disabled=$('lockReader').disabled=false;
    $('workspace').inert=false;
    const destroy=cleanup;cleanup=null;
    try{destroy?.()}catch{}
    $('workspace').replaceChildren();
    $('signedIn').replaceChildren()
  }
  function reset(){
    revision++;
    clearWorkspace();
    gate=chosen=null;
    $('memberList').replaceChildren();$('chosen').replaceChildren();
    $('createdHint').hidden=true;
    show('identities');
    $('retryMembers').hidden=true
  }
  async function picker(note=''){
    reset();
    const reason=!auth?.secure?'请在浏览器中直接打开 HTTPS 链接。':
      !auth.configured||!window.StudioWorkspace?.mount?'协作服务尚未连接，请稍后重试。':'';
    const turn=begin();
    $('membersStatus').textContent=reason||'正在读取成员…';
    if(reason)return;
    try{
      const people=await auth.members();
      if(turn!==revision)return;
      list(people);
      $('membersStatus').textContent=note
    }catch(err){
      if(turn!==revision)return;
      busy(false);
      $('retryMembers').hidden=false;
      $('membersStatus').textContent=errorText(err,'无法载入成员，请重试。')
    }
  }
  function exit(note){
    auth?.logout();
    picker(note)
  }
  function badge(person){
    const avatar=document.createElement('span'),name=document.createElement('span');
    avatar.className='avatar';
    avatar.setAttribute('aria-hidden','true');
    avatar.textContent=Array.from(person.name)[0];
    name.className='name';name.textContent=person.name;
    return [avatar,name]
  }
  function choose(person,created=false){
    if(working||(!created&&$('identities').hidden))return;
    chosen=person;
    show('loginForm');
    $('chosen').replaceChildren(...badge(person));
    $('loginName').value=person.name;
    $('createdHint').hidden=!created;
    $('password').focus()
  }
  function list(people){
    busy(false);
    $('identityHeading').focus();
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
  const fourDigits=text=>/^[0-9]{4}$/.test(text);
  const personalPrompt='个人密码须为四位半角数字。';
  for(const field of [$('newPassword'),$('password')])field.addEventListener('paste',event=>{
    if(!event.clipboardData)return;
    const text=event.clipboardData.getData('text');
    event.preventDefault();
    const value=text.length===4?text:
      field.value.slice(0,field.selectionStart)+text+field.value.slice(field.selectionEnd);
    if(!/^[0-9]{1,4}$/.test(value)){
      field.value='';message(field,personalPrompt);return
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
    if(!field.value){message(field,'请输入注册口令。');return}
    const turn=begin();
    try{
      const pending=auth.open(field.value);
      field.value='';
      const next=await pending;
      if(turn!==revision)return;
      gate=next;
      show('createForm','newName')
    }catch(err){
      if(turn!==revision)return;
      busy(false);message(field,errorText(err,'验证未通过，请重试。'))
    }
  };
  $('newMember').onclick=()=>{
    if(!working&&!$('identities').hidden)show('unlockForm','pin')
  };
  $('retryMembers').onclick=()=>picker();
  for(const back of document.querySelectorAll('.back'))back.onclick=()=>{if(!working)exit()};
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
      gate=null;
      busy(false);choose(next,true)
    }catch(err){
      if(turn!==revision)return;
      gate=null;
      show('unlockForm','pin');
      const reason=err.status===409?'这个姓名已被使用。':
        err.status===401?'验证已过期。':'未能确认创建结果，请先返回查看成员列表。';
      $('status').textContent=errorText(err,reason)+'如需继续，请重新验证。'
    }
  };
  $('loginForm').onsubmit=async event=>{
    event.preventDefault();
    if(working||!chosen||$('loginForm').hidden)return;
    const field=$('password');
    if(!fourDigits(field.value)){message(field,personalPrompt);return}
    const turn=begin();
    let signedIn=false;
    try{
      const pending=auth.login(chosen.id,field.value);
      field.value='';
      const session=await pending;
      if(turn!==revision)return;
      signedIn=true;
      $('signedIn').replaceChildren(...badge(session.user));
      account.textContent=Array.from(session.user.name)[0];
      account.title=session.user.name+'，展开账户菜单';
      account.setAttribute('aria-label',account.title);
      $('gate').hidden=true;
      $('reader').hidden=false;
      resetFields();
      $('chosen').replaceChildren();$('memberList').replaceChildren();
      chosen=null;
      const dispose=await window.StudioWorkspace.mount($('workspace'),session);
      if(turn!==revision){dispose?.();return}
      cleanup=dispose;
      dockAccount();
      busy(false)
    }catch(err){
      if(turn!==revision)return;
      if(signedIn){exit('校订台载入失败，请重新登录。');return}
      busy(false);field.value='';message(field,errorText(err,'个人密码不正确，请重试。'))
    }
  };
  async function beforeLeaving(){
    if($('lockReader').disabled)return false;
    closeMenu(false);
    if(!cleanup?.beforeLogout)return true;
    const turn=revision;
    account.disabled=$('switchMember').disabled=$('lockReader').disabled=true;
    $('workspace').inert=true;
    let saved=false;
    try{saved=await cleanup.beforeLogout()}catch{}
    if(turn!==revision)return false;
    if(!saved)saved=await confirmDiscard();
    if(turn!==revision)return false;
    $('workspace').inert=false;
    account.disabled=$('switchMember').disabled=$('lockReader').disabled=false;
    if(!saved)account.focus();
    return saved
  }
  $('switchMember').onclick=$('lockReader').onclick=async()=>{
    const turn=revision;
    if(!$('reader').hidden&&await beforeLeaving()&&turn===revision)exit()
  };
  window.addEventListener('studio:session-expired',()=>picker(gate?'验证已过期，请重新验证。':'登录已过期，请重新登录。'));
  window.addEventListener('pagehide',()=>{auth?.logout();reset()});
  window.addEventListener('pageshow',e=>{if(e.persisted)picker()});
  picker()
})();
