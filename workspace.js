// The parent owns authentication. A session's bound request function stops
// working as soon as the parent changes identity. Never pass a bearer in a URL.
window.StudioWorkspace=(()=>{
  'use strict';
  function mount(host,session){
    if(!session?.user?.id||typeof session.request!=='function')throw Error('请先登录。');
    const frame=document.createElement('iframe');
    frame.title='书稿协作校订台';
    frame.allow='clipboard-write';
    frame.referrerPolicy='no-referrer';
    frame.src='./workspace.html?v=368359aab94e6685';
    let live=true;
    frame.onload=()=>{
      if(!live)return;
      const open=frame.contentWindow?.openStudio;
      if(typeof open==='function')open(session);
      else host.textContent='校订台载入失败，请刷新页面。';
    };
    host.replaceChildren(frame);
    function cleanup(){
      live=false;
      frame.onload=null;
      frame.contentWindow?.closeStudio?.();
      frame.remove();
    }
    cleanup.beforeLogout=async()=>!live||await (frame.contentWindow?.syncStudio?.()??true);
    return cleanup;
  }
  return Object.freeze({mount});
})();
