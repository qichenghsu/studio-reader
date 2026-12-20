'use strict';
// The plain text in each row stays free of markup. All offsets are UTF-16
// offsets into a paragraph without its automatic list marker, like a DOM range.
globalThis.StudioReview = (() => {
  'use strict';
  const states = new WeakMap();
  const list = x => Array.isArray(x) ? x : [];
  const copy = array => array.map(item => ({...item}));
  const sort = (x,y) => x.k-y.k || x.start-y.start;
  const cut = (text,start,len,put) => text.slice(0,start)+put+text.slice(start+len);
  const validBoundary = (s,i) => i>=0 && i<=s.length &&
    !(i>0 && i<s.length && /[\uD800-\uDBFF]/.test(s[i-1]) && /[\uDC00-\uDFFF]/.test(s[i]));
  const cache = new WeakMap();
  const graphemes = typeof Intl !== 'undefined' && Intl.Segmenter ?
    new Intl.Segmenter('zh',{granularity:'grapheme'}) : null;
  const tokens = s => graphemes ? Array.from(graphemes.segment(s),v=>v.segment) : [...s];

  // Equal prefix/suffix trimming makes single keystrokes linear. Match a
  // phrase in preference to whitespace when a break moves across a character.
  function changes(a,b) {
    if(a===b) return [];
    const x=tokens(a), y=tokens(b);
    let i=0,j=0,left=0,right=0,m=x.length,n=y.length;
    while(i<m && j<n && x[i]===y[j]) { left+=x[i++].length; right+=y[j++].length }
    while(i<m && j<n && x[m-1]===y[n-1]) { m--; n-- }
    const w=n-j+1, start=i;
    if(i===m || j===n || (m-i+1)*w>4000000) {
      return [{fromA:left,toA:left+x.slice(i,m).join('').length,fromB:right,toB:right+y.slice(j,n).join('').length}];
    }
    const table=new Uint32Array((m-i+1)*w);
    const weight=x.map(char=>/^\s+$/u.test(char)?1:3);
    for(let u=m-1;u>=i;u--) {
      const row=(u-start)*w-start;
      for(let v=n-1;v>=j;v--) {
        const t=row+v;
        table[t]=x[u]===y[v] ? table[t+w+1]+weight[u] : Math.max(table[t+1],table[t+w]);
      }
    }
    const spans=[];
    while(i<m || j<n) {
      if(i<m && j<n && x[i]===y[j]) {left+=x[i++].length;right+=y[j++].length;continue}
      const fromA=left,fromB=right;
      while((i<m || j<n) && (i>=m || j>=n || x[i]!==y[j])) {
        const t=(i-start)*w+j-start;
        if(i<m && (j>=n || table[t+w]>=table[t+1])) left+=x[i++].length;
        else right+=y[j++].length;
      }
      spans.push({fromA,toA:left,fromB,toB:right});
    }
    return spans;
  }

  // Translate an untouched range through an ordered set of edits. Adjacent
  // typing belongs to the user. Edits inside an anchor are never overwritten.
  function translate(start,len,edits) {
    let shift=0;
    for(const t of edits) {
      if(len===0 && t.fromA===start && t.toA===start) return null;
      if(t.toA<=start) shift+=(t.toB-t.fromB)-(t.toA-t.fromA);
      else if(t.fromA<start+len) return null;
      else break;
    }
    return start+shift;
  }

  // Parallel phrases may be identical. Require an anchor to agree when
  // aligned from either end before applying it to a different draft.
  function rebase(p,text) {
    if(p.base===text)return p;
    const reverse=s=>tokens(s).reverse().join('');
    const forward=changes(p.base,text), backward=changes(reverse(p.base),reverse(text));
    function locate(pos,before) {
      const len=before.length;
      const start=translate(pos,len,forward);
      const end=translate(p.base.length-pos-len,len,backward);
      return start!==null && end!==null && start===text.length-len-end &&
        text.startsWith(before,start) ? start : null;
    }
    const start=locate(p.start,p.before);
    if(start!==null)return {...p,start};
    // A hand edit in the context between two suggested changes is safe.
    // Apply only when every changed fragment still has an unambiguous anchor.
    const pieces=[];
    for(const d of changes(p.before,p.after)) {
      const before=p.before.slice(d.fromA,d.toA);
      const pos=locate(p.start+d.fromA,before);
      const last=pieces.at(-1);
      if(pos===null || (last && last.start+last.before.length>pos))return null;
      pieces.push({start:pos,before,after:p.after.slice(d.fromB,d.toB)});
    }
    if(!pieces.length)return null;
    const first=pieces[0].start, last=pieces.at(-1);
    const before=text.slice(first,last.start+last.before.length);
    let after=before;
    for(const part of pieces.reverse())after=cut(after,part.start-first,part.before.length,part.after);
    return before===after?null:{...p,start:first,before,after};
  }

  function revert(text,proposals) {
    for(let i=proposals.length-1;i>=0;i--) {
      const p=proposals[i];
      if(text.slice(p.start,p.start+p.after.length)!==p.after) throw Error('建议位置已变化，请重新核对修改稿。');
      text=cut(text,p.start,p.after.length,p.before);
    }
    return text;
  }

  function confirmed(c) {
    const s=states.get(c);
    return c.rows.map((row,k)=>s?revert(row.b,s.pending.filter(p=>p.k===k)):row.b);
  }
  function snapshot(c) {
    const s=states.get(c), texts={};
    if(!s)return {version:1,pending:[],decisions:[],texts};
    for(const p of s.pending) texts[p.k]=c.rows[p.k].b;
    return {...committed(c),pending:copy(s.pending),texts};
  }
  function committed(c) {
    const s=states.get(c);
    const result={version:1,pending:[],decisions:copy(s?.decisions||[])};
    if(s?.conflicts.length)result.conflicts=s.conflicts.filter(safeId).map(({id,k,reason})=>({id,k,reason}));
    if(s?.comments.length)result.comments=copy(s.comments);
    // Store only remnants of proposals edited by hand. Their anchors are
    // relative to the confirmed text, which excludes all pending previews.
    let row,delta=0;
    for(const p of s?.pending||[]) {
      if(p.k!==row) {row=p.k;delta=0}
      if(p.partial) {
        const {id,k,before,after}=p;
        (result.partials??=[]).push({id,k,start:p.start-delta,before,after});
      }
      delta+=p.after.length-p.before.length;
    }
    return result;
  }
  const pending = c => copy(states.get(c)?.pending||[]);
  const conflicts = c => copy(states.get(c)?.conflicts||[]);
  const safeId = x => typeof x?.id==='string' && x.id.trim().length>0;
  function valid(c,p) {
    return safeId(p) && Number.isInteger(p.k) && c.rows[p.k] && c.rows[p.k].j!==null &&
      Number.isInteger(p.start) && typeof p.before==='string' && typeof p.after==='string' &&
      p.before!==p.after && typeof p.base==='string' && !/[\r]/.test(p.after);
  }
  // One decision per suggestion. A final decision replaces the first pass,
  // preserving the original order in both browser and project snapshots.
  const forSecond=status=>status==='firstAccepted'||status==='discussion';
  const validVote=(vote,round)=>typeof vote==='boolean'||(vote==='discuss'&&round===1);
  function record(s,p,status,round) {
    const item={id:p.id,k:p.k,status};
    if(round===1 || round===2)item.round=round;
    const index=s.decisions.findIndex(d=>d.id===p.id);
    if(index<0)s.decisions.push(item);
    else s.decisions[index]=item;
  }
  function conflict(s,p,reason) {
    s.conflicts.push({id:p?.id,k:p?.k,before:p?.before||'',after:p?.after||'',reason});
  }

  // Each chapter can supply suggestions [{id,k,base,start,before,after}].
  // base is the precise, pre-proposal text of row k (title = 0), start is
  // relative to base. IDs are stable and unique across revisions of a chapter.
  // No author is inferred from a plain Markdown change or a legacy draft.
  function init(c,state) {
    const s={pending:[],decisions:[],conflicts:[],comments:[]}, seen=new Set();
    states.set(c,s);
    if(state?.version===1) {
      for(const entry of list(state.comments)) {
        if(safeId(entry) && (entry.round===1 || entry.round===2) &&
           typeof entry.text==='string' && typeof entry.at==='string')s.comments.push({...entry});
      }
      for(const d of list(state.decisions)) {
        if(!safeId(d) || seen.has(d.id))continue;
        if(['accepted','rejected','manual'].includes(d.status)) {
          // Legacy decisions have no round and are already final.
          record(s,d,d.status,d.round);seen.add(d.id);
        } else if(forSecond(d.status) && d.round===1 && Number.isInteger(d.k)) {
          // Keep the proposal eligible for restoration from either source.
          record(s,d,d.status,1);
        }
      }
      for(const item of list(state.conflicts)) {
        if(!safeId(item) || seen.has(item.id))continue;
        const source=list(c.suggestions).find(p=>p?.id===item.id);
        if(source || Number.isInteger(item.k)) {
          conflict(s,source||item,item.reason||'该处与当前草稿冲突。');
          seen.add(item.id);
        }
      }
      for(const p of copy(list(state.pending)).sort(sort)) {
        if(!safeId(p) || seen.has(p.id)) continue;
        seen.add(p.id);
        const text=c.rows[p.k]?.b, prev=s.pending.at(-1);
        if(!valid(c,p) || text!==state.texts?.[p.k] || !validBoundary(text,p.start) ||
           !text.startsWith(p.after,p.start) || !validBoundary(text,p.start+p.after.length) ||
           (prev?.k===p.k && prev.start+prev.after.length>p.start)) {
          conflict(s,p,'草稿位置已变化，已保留当前文字。');continue
        }
        // Older browser drafts already kept the surviving fragments but
        // did not mark them for transfer to another reviewer's project.
        if(p.round===undefined && !p.partial) {
          const source=list(c.suggestions).find(x=>x?.id===p.id && x.k===p.k);
          if(source && (source.before!==p.before || source.after!==p.after))p.partial=true;
        }
        s.pending.push(p);
      }
    }
    for(const p of list(c.suggestions)){
      if(!p.requiresFigure||decision(c,p.requiresFigure)!=='rejected')continue;
      seen.add(p.id);
      const active=s.pending.find(q=>q.id===p.id);
      if(active&&undoPreview(c,s,active))s.pending.splice(s.pending.indexOf(active),1);
    }
    const baseline=confirmed(c);
    // Rebase against the same user draft first, then place proposals in
    // order. This also disambiguates repeated phrases in the same paragraph.
    const incoming=[];
    const partials=new Map(list(state?.version===1 && state.partials).filter(safeId).map(p=>[p.id,p]));
    for(const source of list(c.suggestions)) {
      if(safeId(source) && seen.has(source.id))continue;
      const partial=partials.get(source?.id);
      if(partial && partial.k!==source.k) {
        conflict(s,source,'建议段落已变化，已保留当前文字。');continue
      }
      const p=partial?{...partial,base:baseline[partial.k]}:source;
      if(safeId(p))seen.add(p.id);
      if(!valid(c,p) || !validBoundary(p.base,p.start) || !p.base.startsWith(p.before,p.start) ||
         !validBoundary(p.base,p.start+p.before.length)) {
        conflict(s,p,'建议缺少有效的段落位置。');continue
      }
      const text=baseline[p.k];
      const next=rebase(p,text);
      if(!next) {
        conflict(s,p,'这里已有手动修改，已保留当前文字。');continue
      }
      const item={id:p.id,k:p.k,before:next.before,after:next.after,base:source.base,start:next.start};
      if(partial)item.partial=true;
      incoming.push(item);
    }
    for(const p of incoming.sort(sort)) {
      const current=c.rows[p.k], prior=[];
      let delta=0;
      for(const q of s.pending)if(q.k===p.k) {
        const fromA=q.start-delta;
        prior.push({fromA,toA:fromA+q.before.length,fromB:q.start,toB:q.start+q.after.length});
        delta+=q.after.length-q.before.length;
      }
      const start=translate(p.start,p.before.length,prior);
      if(start===null || !current.b.startsWith(p.before,start)) {
        conflict(s,p,'建议与其他待审内容重叠，未自动套用。');continue
      }
      p.start=start;
      current.b=cut(current.b,start,p.before.length,p.after);
      for(const q of s.pending)if(q.k===p.k && q.start>=start && q.after.length>0) {
        q.start+=p.after.length-p.before.length;
      }
      s.pending.push(p);s.pending.sort(sort);
    }
    // Only a saved first-round decision for this particular suggestion unlocks round
    // two. A pending entry alone (including an old draft) cannot grant it.
    for(const p of s.pending) {
      p.round=s.decisions.some(d=>d.id===p.id && d.k===p.k && forSecond(d.status))?2:1;
    }
    return pending(c);
  }

  // Layout links use stable IDs from the book. Neither side casts a vote for
  // its partner. A rejected partner makes the substitution inapplicable.
  const decision=(c,id)=>states.get(c)?.decisions.find(d=>d.id===id)?.status;
  const carrier=(c,id)=>list(c.suggestions).find(p=>p.requiresFigure===id);
  function joins(c,approved=false){
    const s=states.get(c);
    return list(c.suggestions).filter(p=>p.joinNext===p.k+1&&c.rows[p.joinNext]?.j!=null&&
      (decision(c,p.id)==='accepted'||(!approved&&s?.pending.some(q=>q.id===p.id))));
  }
  function linkedText(c,p,value){
    // Only the omitted tail belongs to the figure. Preserve edits before the
    // introduction and after a leading diagram, including an empty replacement.
    const full=p.fallbackAfter;
    if(typeof full!=='string'||!full.startsWith(p.after))return null;
    const tail=full.slice(p.after.length);
    if(!tail||value.includes(tail)||value.includes(p.before))return value;
    const expected=cut(p.base,p.start,p.before.length,p.after);
    const offset=p.start+p.after.length;
    let at=translate(offset,0,changes(expected,value));
    if(at===null){
      if(offset===0)at=0;
      else if(offset===expected.length)at=value.length;
      else return null;
    }
    return cut(value,at,0,tail);
  }
  function plainText(c,k,value){
    const p=list(c.suggestions).find(p=>p.k===k&&p.requiresFigure);
    if(!p||decision(c,p.requiresFigure)==='rejected'||decision(c,p.id)==='rejected')return value;
    if(states.get(c)?.pending.some(q=>q.id===p.id))return value;
    return linkedText(c,p,value)??value;
  }
  function undoPreview(c,s,p){
    const row=c.rows[p.k];
    if(!row.b.startsWith(p.after,p.start))return false;
    row.b=cut(row.b,p.start,p.after.length,p.before);
    for(const q of s.pending.slice(s.pending.indexOf(p)+1))if(q.k===p.k)q.start+=p.before.length-p.after.length;
    return true;
  }
  function decide(c,id,accept,round=1) {
    const s=states.get(c),index=s?.pending.findIndex(p=>p.id===id)??-1;
    if(index<0 || !validVote(accept,round))return false;
    const p=s.pending[index], row=c.rows[p.k];
    if(round!==p.round || !row.b.startsWith(p.after,p.start))return false;
    if(round===1 && accept) {
      record(s,p,accept==='discuss'?'discussion':'firstAccepted',1);
      p.round=2;
      return true;
    }
    if(!accept&&!undoPreview(c,s,p))return false;
    s.pending.splice(index,1);
    record(s,p,accept?'accepted':'rejected',round);
    return true;
  }

  // A rejected text replacement restores its original wording. Its associated
  // illustration stays in history, but is no longer a second rendering of it.
  function figureStatus(c,id) {
    const figure=list(c.figures).find(f=>f.id===id);
    if(!figure)return null;
    const linked=carrier(c,id);
    if(linked&&decision(c,linked.id)==='rejected')return 'inactive';
    return states.get(c)?.decisions.find(d=>d.id===id && d.k===figure.k)?.status||'pending';
  }
  function decideFigure(c,id,accept,round=1) {
    const s=states.get(c), figure=list(c.figures).find(f=>f.id===id);
    if(!s || !figure || !validVote(accept,round))return false;
    const current=figureStatus(c,id);
    if(!((round===1 && current==='pending') || (round===2 && forSecond(current))))return false;
    const linked=carrier(c,id);
    if(!accept&&linked){
      const pending=s.pending.find(q=>q.id===linked.id);
      if(pending){
        if(!undoPreview(c,s,pending))return false;
        s.pending.splice(s.pending.indexOf(pending),1);
      }else if(['accepted','manual'].includes(decision(c,linked.id))){
        const row=c.rows[linked.k];
        const restored=linkedText(c,linked,row.b);
        if(restored===null)return false;
        row.b=restored;
      }
    }
    record(s,figure,accept==='discuss'?'discussion':accept?(round===1?'firstAccepted':'accepted'):'rejected',round);
    return true;
  }

  // Each reviewer owns a separate editable note on a change or figure.
  // Keep exact whitespace while typing, including during IME composition.
  function comment(c,id,text,round=1) {
    const s=states.get(c);
    if(!s || !safeId({id}) || typeof text!=='string' ||
       (round!==1 && round!==2))return false;
    const index=s.comments.findIndex(n=>n.id===id && n.round===round);
    if(!text) {
      if(index>=0)s.comments.splice(index,1);
    } else if(s.comments[index]?.text!==text) {
      const entry={id,round,text,at:new Date().toISOString()};
      if(index<0)s.comments.push(entry);
      else s.comments[index]=entry;
    }
    return true;
  }
  const comments=(c,id)=>copy((states.get(c)?.comments||[]).filter(n=>id===undefined || n.id===id));

  // Restoring a whole row is a manual edit, never a reviewer's vote.
  function restore(c,k) {
    const s=states.get(c), row=c.rows[k];
    if(!s || !row)return false;
    const removed=s.pending.filter(p=>p.k===k);
    if(!removed.length && row.a===row.b)return false;
    for(const p of removed)record(s,p,'manual');
    s.pending=s.pending.filter(p=>p.k!==k);
    row.b=row.a;
    return true;
  }

  // If the user edits part of a multi-change proposal, retain independent
  // subchanges. Rejecting the remainder must never undo the user's typing.
  function residual(p,edits,text) {
    const untouched=[];
    for(const t of changes(p.before,p.after)) {
      const after=p.after.slice(t.fromB,t.toB);
      const start=translate(p.start+t.fromB,after.length,edits);
      if(start!==null && text.startsWith(after,start)) {
        untouched.push({start,before:p.before.slice(t.fromA,t.toA),after});
      }
    }
    if(!untouched.length)return null;
    const start=untouched[0].start,last=untouched.at(-1);
    const after=text.slice(start,last.start+last.after.length);
    const before=revert(after,untouched.map(q=>({...q,start:q.start-start})));
    return before===after?null:{...p,start,before,after,partial:true};
  }
  function edit(c,k,text) {
    const row=c.rows[k];
    if(row.b===text)return false;
    const s=states.get(c);
    if(s?.pending.some(p=>p.k===k)) {
      const edits=changes(row.b,text), out=[];
      for(const p of s.pending) {
        if(p.k!==k) {out.push(p);continue}
        const start=translate(p.start,p.after.length,edits);
        const next=start!==null && text.startsWith(p.after,start)?{...p,start}:residual(p,edits,text);
        if(!next)record(s,p,'manual');
        else {
          // Typing beside a suggestion only moves its anchor. A changed
          // proposal needs a fresh first pass on the remaining fragments.
          if(p.round===2 && (next.before!==p.before || next.after!==p.after)) {
            next.round=1;
            s.decisions=s.decisions.filter(d=>d.id!==p.id);
          }
          out.push(next);
        }
      }
      s.pending=out;
    }
    row.b=text;
    return true;
  }

  // Compose original -> confirmed -> visible by aligning both paths at
  // each code point in the confirmed draft. This keeps adjacent changes of
  // different authors distinct, including deletions and empty-line anchors.
  function path(a,b,spans) {
    const out=[];
    let i=0,j=0;
    function run(toA,toB,source,id) {
      while(i<toA || j<toB) {
        const fromA=i, fromB=j;
        if(i<toA)i+=a.codePointAt(i)>65535?2:1;
        if(j<toB)j+=b.codePointAt(j)>65535?2:1;
        out.push({fromA,toA:i,fromB,toB:j,source,id});
      }
    }
    for(const d of spans) {
      run(d.fromA,d.fromB);
      run(d.toA,d.toB,d.source,d.id);
    }
    run(a.length,b.length);
    return out;
  }
  function mixed(a,m,b,proposals,manual) {
    let delta=0;
    const proposed=[];
    for(const p of proposals) {
      const from=p.start-delta;
      for(const d of changes(p.before,p.after)) {
        proposed.push({fromA:from+d.fromA,toA:from+d.toA,fromB:p.start+d.fromB,
          toB:p.start+d.toB,source:'assistant',id:p.id});
      }
      delta+=p.after.length-p.before.length;
    }
    if(!manual.length)return proposed;
    const left=path(a,m,manual),right=path(m,b,proposed),spans=[];
    let i=0,j=0,atA=0,atB=0;
    function emit(toA,toB,source,id) {
      const last=spans.at(-1);
      if(source) {
        if(last && last.toA===atA && last.toB===atB && last.source===source && last.id===id) {
          last.toA=toA;last.toB=toB;
        } else spans.push({fromA:atA,toA,fromB:atB,toB,source,id});
      }
      atA=toA;atB=toB;
    }
    while(i<left.length || j<right.length) {
      const x=left[i],y=right[j];
      if(x && x.fromB===x.toB) {emit(x.toA,atB,x.source);i++}
      else if(y && y.fromA===y.toA) {emit(atA,y.toB,y.source,y.id);j++}
      else {emit(x.toA,y.toB,y.source||x.source,y.id);i++;j++}
    }
    return spans;
  }
  function diff(c,k) {
    const row=c.rows[k], {a,b}=row;
    const proposals=states.get(c)?.pending.filter(p=>p.k===k)||[];
    if(!proposals.length && a===b)return [];
    const key=JSON.stringify(proposals.map(p=>[p.id,p.start,p.before,p.after]));
    const last=cache.get(row);
    if(last && last.key===key && last.a===a && last.b===b)return copy(last.spans);
    const m=revert(b,proposals);
    const manual=changes(a,m).map(d=>({...d,source:'manual'}));
    const spans=proposals.length?mixed(a,m,b,proposals,manual):manual;
    cache.set(row,{a,b,key,spans});
    return copy(spans);
  }

  return {init,edit,restore,diff,changes,decide,confirmed,joins,plainText,committed,pending,snapshot,conflicts,
    figureStatus,decideFigure,comment,comments};
})();

;
// Manual edits are views over the existing operation history. Neither the
// summary nor its optional on-device refinement is written to the manuscript.
globalThis.StudioManual=(()=>{
  'use strict';
  const local={id:'local',name:'本机'};
  const alpha=s=>s.replace(/[\p{P}\s]/gu,'');
  const compact=s=>s.replace(/\s+/gu,'');
  const marks=s=>s.replace(/[^\p{P}]/gu,'');
  const count=s=>[...s].length;
  const number=n=>n<11?'零一两三四五六七八九十'[n]:String(n);
  const short=(s,n=10)=>count(s)<=n?s:[...s].slice(0,n).join('')+'…';
  const quoted=(s,n=10)=>'「'+short(s,n)+'」';
  const symbol={'，':'逗号','。':'句号','；':'分号','、':'顿号','：':'冒号','？':'问号','！':'叹号',
    ',':'英文逗号','.':'英文句点',';':'英文分号',':':'英文冒号','?':'英文问号','!':'英文叹号'};
  const changes=(a,b)=>globalThis.StudioReview.changes(a,b);
  // Colour is a display property. Never turn a manual change into a vote.
  function stageOf(edit,context){
    if(!context.user)return edit.editRound===2?'second':'first';
    const {actor}=edit;
    if(!actor?.id)return 'pending';
    if(actor.role==='first'||actor.role==='second')return actor.role;
    if(actor.role==='member')return 'pending';
    if(actor.id===context.user.id)return context.role===2?'second':context.role===1?'first':'pending';
    const vote=context.events.find(e=>['review','comment'].includes(e.kind)&&e.actor?.id===actor.id&&[1,2].includes(e.round));
    return vote?.round===2?'second':vote?.round===1?'first':'pending';
  }

  // Carry provenance through each edit in UTF-16 coordinates. A final diff
  // can coalesce two adjacent replacements made by different reviewers.
  function ownership(row,k,context){
    const left=[];let right=[];
    let text=row.a,origins=Array.from({length:text.length},(_,i)=>i);
    function advance(next,stage){
      if(text===next)return;
      const diff=changes(text,next);
      for(let i=diff.length-1;i>=0;i--){
        const {fromA,toA,fromB,toB}=diff[i],count=toB-fromB;
        const prior=origins.slice(fromA,toA);
        if(stage)for(const index of prior)if(index!=null)left[index]=stage;
        // Retain the corresponding original positions for later overwrites.
        const mapped=Array.from({length:count},(_,n)=>prior[n]);
        origins=origins.slice(0,fromA).concat(mapped,origins.slice(toA));
        right=right.slice(0,fromA).concat(Array(count).fill(stage),right.slice(toA));
      }
      text=next;
    }
    right.length=text.length;
    for(const event of context.events){
      if(event.kind!=='edit'||event.k!==k||typeof event.text!=='string'||event.composing||event.isComposing)continue;
      if(typeof event.before==='string')advance(event.before);
      advance(event.text,stageOf(event,context));
    }
    // Only the live session's unacknowledged typing can inherit its role.
    if(context.preview!=null)advance(context.preview);
    advance(row.b,context.preview!=null?stageOf({actor:context.user},context):undefined);
    return {A:left,B:right,fallback:context.user?'pending':'first'};
  }
  const cardId=(c,k)=>'manual-'+c.id+'-'+k;
  const lineCount=s=>s.split('\n').length;
  const diffCache=new WeakMap();
  // Keep a common suffix such as the "a" in Beta → Gamma inside both
  // quotations. Segment Thai on word boundaries when supported as well.
  const words=globalThis.Intl?.Segmenter?new Intl.Segmenter('th',{granularity:'word'}):null;
  function phrase(text,start,end){
    if(words && /[\p{Script=Latin}\p{Script=Thai}]/u.test(text.slice(start,end))){
      const segments=words.segment(text);
      const first=segments.containing(start),last=segments.containing(end-1);
      if(first?.isWordLike)start=first.index;
      if(last?.isWordLike)end=last.index+last.segment.length;
    }
    return text.slice(start,end).replace(/\s+/gu,' ').trim();
  }
  function facts(before,after,ops){
    const result=[];
    const add=(kind,text)=>result.push({kind,text});
    const a=alpha(before),b=alpha(after);
    const cut=ops.map(d=>before.slice(d.fromA,d.toA)).join('');
    const put=ops.map(d=>after.slice(d.fromB,d.toB)).join('');
    const removed=alpha(cut),inserted=alpha(put);
    const oldN=lineCount(before),newN=lineCount(after);
    const x=marks(cut),y=marks(put);
    const differentWords=a!==b, differentMarks=marks(before)!==marks(after) || (a===b && compact(before)!==compact(after));
    const differentLines=oldN!==newN || cut.includes('\n') || put.includes('\n');
    const phrases=after.split('\n').map(s=>s.trim()).filter(Boolean);
    const opening=phrases.length>=3 && [...alpha(phrases[0])].slice(0,2).join('');
    const parallel=opening && count(opening)===2 && phrases.every(s=>alpha(s).startsWith(opening));
    if(differentLines){
      const subject=!differentWords&&a&&count(a)<=12?'把'+quoted(a,12):'把这段文字';
      if(newN>oldN && !before && after.trim())add('multi_line_insertion','新增了'+number(newN)+'行内容');
      else if(newN>oldN && phrases.length===newN && parallel)
        add('parallel_lines','把以'+quoted(opening)+'开头的'+number(newN)+'句分行排列');
      else if(newN>oldN && phrases.length<newN)
        add('add_breaks','增加了'+number(newN-oldN)+'处换行');
      else if(newN>oldN)add('split_lines',subject+'分成'+number(newN)+'行');
      else if(newN<oldN && !after)add('delete_lines','删去了原来的'+number(oldN)+'行');
      else if(newN<oldN)add('join_lines','把原来的'+number(oldN)+'行合并成'+number(newN)+'行');
      else add('move_breaks','重新安排了换行位置');
    }
    if(differentWords && !(!before && newN>1) && !(!after && oldN>1)){
      const first=ops[0],last=ops.at(-1);
      const oldPart=phrase(before,first.fromA,last.toA);
      const newPart=phrase(after,first.fromB,last.toB);
      if(!removed && inserted){
        const n=ops.filter(d=>alpha(after.slice(d.fromB,d.toB))).length;
        const sample=n>1?ops.map(d=>alpha(after.slice(d.fromB,d.toB))).find(Boolean):inserted;
        add('insert_words',n>1?'在'+number(n)+'处补入了'+quoted(sample)+'等文字':'补入了'+quoted(sample));
      }else if(removed&&!inserted){
        const n=ops.filter(d=>alpha(before.slice(d.fromA,d.toA))).length;
        const sample=n>1?ops.map(d=>alpha(before.slice(d.fromA,d.toA))).find(Boolean):removed;
        add('remove_words',n>1?'删去了'+quoted(sample)+'等'+number(n)+'处文字':'删去了'+quoted(sample));
      }else if(oldPart && newPart && count(oldPart)+count(newPart)<=24){
        add('replace_phrase','把'+quoted(oldPart,24)+'改为'+quoted(newPart,24));
      }else{
        const sample=ops.map(d=>alpha(after.slice(d.fromB,d.toB))).find(Boolean);
        if(sample)add('rewrite','改写了包含'+quoted(sample)+'的语句');
      }
    }
    if(differentMarks && !differentWords){
      const label=s=>{
        const chars=[...s],first=chars[0];
        return chars.every(v=>v===first)&&symbol[first]?
          (chars.length>1?number(chars.length)+'个':'')+symbol[first]:quoted(s,5);
      };
      if(x&&y&&x!==y)add('replace_punctuation','把'+label(x)+'改为'+label(y));
      else if(x&&!y)add('remove_punctuation','去掉了'+label(x));
      else if(!x&&y)add('insert_punctuation','补上了'+label(y));
      else add('move_punctuation','调整了标点位置');
    }
    if(!result.length){
      const spaces=s=>s.match(/[^\S\n]+/gu)?.join('')||'';
      const amount=count(spaces(after))-count(spaces(before));
      add('spacing',amount? (amount>0?'增加了':'去掉了')+number(Math.abs(amount))+'个空白字符':'调整了空格位置');
    }
    return result;
  }
  const format=list=>list.slice(0,2).map(f=>f.text).join('，并')+'。';

  function anchor(from,at,to,delta=changes(from,to)){
    if(from===to)return at;
    let offset=0;
    for(const op of delta){
      if(at<op.fromA)break;
      if(at<op.toA)return op.fromB;
      offset=op.toB-op.toA;
    }
    return Math.min(to.length,Math.max(0,at+offset));
  }
  // A single input batch can touch several sentences. Map every changed
  // fragment into the current column, not just the card's navigation point.
  function intersects(record,row,side,from,to){
    if(record.canceled)return false;
    const a=side==='a',raw=a?record.before:record.after;
    const delta=changes(raw,row[side]);
    return record.ops.some(op=>{
      const start=anchor(raw,a?op.fromA:op.fromB,row[side],delta);
      const end=anchor(raw,a?op.toA:op.toB,row[side],delta);
      if(start===end){
        if(from===to)return start===from;
        return start>=from&&(start<to||start===row[side].length&&start===to);
      }
      return start<to&&end>from;
    });
  }
  function describe(ch,group){
    const {k,before,after,actor,at,seq}=group,row=ch.rows[k];
    if(before===after)return;
    const ops=changes(before,after);
    const parts=facts(before,after,ops);
    const result={k,id:cardId(ch,k),seq,editSeq:seq,editRound:group.editRound,actor,at,before,after,ops,
      fromA:anchor(before,ops[0].fromA,row.a),fromB:anchor(after,ops[0].fromB,row.b),
      toB:anchor(after,ops.at(-1).toB,row.b),summary:format(parts),source:'diff'};
    diffCache.set(result,parts);
    return result;
  }

  // Replay only older rows that do not have a server-authored "before".
  // Otherwise read the exact prior preview kept by the new operation format.
  function replay(ch,events){
    if(!events.some(e=>e.kind==='edit' && typeof e.before!=='string'))return null;
    const bases=new Map((ch.suggestions||[]).map(p=>[p.k,p.base]));
    const from={...ch,rows:ch.rows.map((r,k)=>({...r,b:bases.get(k)??r.a}))};
    globalThis.StudioReview.init(from);
    return from;
  }
  function fallback(ch,analyses,k){
    const row=ch.rows[k];
    if(row.a===row.b)return;
    const details=analyses?.[k]?.details??globalThis.StudioSentences?.forRow(ch,k)?.details;
    const ops=details?details.flatMap(d=>d.ops).filter(op=>!op.id && op.source!=='assistant'):
      globalThis.StudioReview.diff(ch,k).filter(op=>!op.id && op.source!=='assistant');
    if(!ops.length)return;
    // Remove just the user's edits to recover the displayed pre-edit text
    // without attributing adjacent suggestions to the local editor.
    let before=row.b;
    for(const op of [...ops].reverse()){
      const original=op.before??row.a.slice(op.fromA,op.toA);
      before=before.slice(0,op.fromB)+original+before.slice(op.toB);
    }
    return describe(ch,{k,before,after:row.b,actor:{...local}});
  }
  function records(ch,events=ch.edits||[],analyses){
    const replayed=replay(ch,events),seen=new Set(),groups=[],byRow=new Map();
    const linked=new Set([...events.filter(e=>e.kind==='comment'),...(ch.posts||[])].map(e=>e.editSeq).filter(Boolean));
    let last;
    for(const e of events){
      const {k,kind}=e;
      if(kind!=='edit'){
        if(kind==='review'&&replayed)globalThis.StudioReview.decide(replayed,e.id,e.accept,e.round);
        last=null;continue;
      }
      if(!ch.rows[k] || typeof e.text!=='string' || e.composing || e.isComposing)continue;
      const actor=e.actor?.id?e.actor:local;
      const before=e.before??replayed?.rows[k].b??ch.rows[k].a;
      if(replayed)globalThis.StudioReview.edit(replayed,k,e.text);
      if(/^codex$/i.test(actor.name||'')){seen.add(k);continue}
      if(before===e.text)continue;
      seen.add(k);
      const delta=Date.parse(e.at)-Date.parse(last?.at);
      const sameBatch=e.editBatch?last?.batch===e.editBatch:!last?.batch && delta>=0 && delta<1200;
      if(last && last.k===k && last.actor.id===actor.id && last.after===before &&
          sameBatch && last.editRound===e.editRound && !linked.has(last.seq)){
        Object.assign(last,{seq:e.seq,after:e.text,at:e.at});
      }else{
        last={k,before,after:e.text,actor,at:e.at,seq:e.seq,batch:e.editBatch,editRound:e.editRound};
        groups.push(last);
      }
    }
    for(const group of groups){
      const {k,before,after}=group;
      if(before===after)continue;
      if(!byRow.has(k))byRow.set(k,[]);
      const row=byRow.get(k);
      // A complete undo collapses only the canceled part of this row's
      // history. Keep any commented record available for its conversation.
      const prior=row.findLastIndex(g=>g.before===after);
      if(prior>=0 || after===ch.rows[k].a){
        for(const old of row.splice(Math.max(prior,0)))old.canceled=true;
        group.canceled=true;
      }else row.push(group);
    }
    const result=[];
    for(const group of groups){
      if(group.canceled && !linked.has(group.seq))continue;
      const card=describe(ch,group);
      if(card){if(group.canceled)card.canceled=true;result.push(card)}
    }
    ch.rows.forEach((_,k)=>{
      if(!seen.has(k)){
        const old=fallback(ch,analyses,k);
        if(old)result.push(old);
      }
    });
    return result;
  }
  // Classify anonymous editing measurements only. No manuscript characters,
  // names, URLs or model text ever reach the prompt or the returned UI.
  const labels=['split_lines','parallel_lines','join_lines','move_breaks','add_breaks',
    'multi_line_insertion','delete_lines','insert_words','remove_words','replace_phrase',
    'rewrite','replace_punctuation','insert_punctuation','remove_punctuation','move_punctuation','spacing'];
  const shapeCache=new Map();
  let running=0;
  function shape(record,parts){
    const {before,after,ops}=record;
    const removed=ops.map(d=>before.slice(d.fromA,d.toA)).join('');
    const inserted=ops.map(d=>after.slice(d.fromB,d.toB)).join('');
    return {
      linesBefore:lineCount(before),linesAfter:lineCount(after),
      nonEmptyLinesAfter:after.split('\n').filter(s=>s.trim()).length,
      repeatedOpening:parts.some(p=>p.kind==='parallel_lines'),
      lineBreaksDeleted:lineCount(removed)-1,lineBreaksAdded:lineCount(inserted)-1,
      charactersDeleted:count(alpha(removed)),charactersAdded:count(alpha(inserted)),
      punctuationDeleted:count(marks(removed)),punctuationAdded:count(marks(inserted)),
      wordingPreserved:alpha(before)===alpha(after),
      punctuationPreserved:marks(before)===marks(after),changedSpans:ops.length
    };
  }
  async function classify(key,api){
    if(shapeCache.has(key))return shapeCache.get(key);
    if(running>=2)return null;
    running++;
    const job=(async()=>{
      const controller=new AbortController(),{signal}=controller;
      let timer,session;
      const timeout=new Promise(resolve=>{
        timer=setTimeout(()=>{controller.abort();resolve(null)},3400);
      });
      async function predict(){
        const io=[{type:'text',languages:['en']}];
        const options={expectedInputs:io,expectedOutputs:io};
        if(await api.availability(options)!=='available'||signal.aborted)return null;
        session=await api.create({...options,signal});
        if(signal.aborted){session?.destroy?.();return null}
        const responseConstraint={type:'object',properties:{focus:{type:'string',enum:labels}},
          required:['focus'],additionalProperties:false};
        const result=await session.prompt(
          'Choose the primary action for a concise editorial summary from these anonymous measurements. '+
          'For a new line per parallel phrase use parallel_lines. For line breaks elsewhere use split_lines, '+
          'join_lines or move_breaks. If only punctuation changed, classify its insertion, replacement or removal. '+
          'Prefer a concrete phrase change over general rewriting when few words changed. '+
          'Respond with one JSON object with the focus field. Measurements: '+key,
          {signal,responseConstraint});
        return JSON.parse(result)?.focus;
      }
      try{return await Promise.race([predict(),timeout])}
      catch{return null}
      finally{
        clearTimeout(timer);
        try{session?.destroy?.()}catch{}
        running--;
      }
    })();
    if(shapeCache.size>=96)shapeCache.delete(shapeCache.keys().next().value);
    shapeCache.set(key,job);
    const focus=await job;
    if(!focus)shapeCache.delete(key);
    return focus;
  }
  async function summarize(record){
    const fallback={source:'diff',summary:record.summary};
    const parts=diffCache.get(record);
    if(!parts?.length)return fallback;
    try{
      const api=globalThis.LanguageModel;
      if(!api?.availability||!api?.create)return fallback;
      const focus=await classify(JSON.stringify(shape(record,parts)),api);
      const chosen=parts.find(f=>f.kind===focus);
      if(!chosen)return fallback;
      return {source:'ai',summary:format([chosen,...parts.filter(f=>f!==chosen)])};
    }catch{return fallback}
  }
  return Object.freeze({records,summarize,intersects,stageOf,ownership});
})();

;
// The two reading columns colour whole sentences or a complete editorial
// selection. Offsets are UTF-16 [from,to).
globalThis.StudioSentences = (() => {
  'use strict';
  const terminal = /(?:[。！？!?｡．]+|…{2,}|\.{2,}|\.)(?:[。！？!?｡．.…]*[”’」』】）》〉〕»›)"']*)/gu;

  function stops(text) {
    const result = new Set([0, text.length]);
    const end = text.trimEnd().length;
    // A trailing Enter belongs to the preceding sentence. Mid-sentence
    // semicolons, commas, decimals, and full stops inside words do not split it.
    for (const match of text.matchAll(terminal)) {
      const next = match.index + match[0].length;
      if (next >= end) break;
      if (match[0] === '.' && /[\p{L}\p{N}]/u.test(text[next]) &&
          /[a-zA-Z0-9]/.test(text[match.index-1])) continue;
      result.add(next);
    }
    return result;
  }

  // An edit can add or remove a sentence stop. Only split at boundaries shared
  // by the two texts in an unchanged run, so the corresponding sentences stay
  // paired. A new/removed LF therefore cannot truncate the highlighted sentence.
  function anchors(a,b,ops) {
    const sa = stops(a), sb = stops(b), pairs = [[0,0]];
    function add(i,j) {
      const prev = pairs[pairs.length-1];
      if (prev[0] !== i || prev[1] !== j) pairs.push([i,j]);
    }
    function equal(startA,startB,endA) {
      for (let i=startA,j=startB; i<=endA; i++,j++) {
        if (sa.has(i) && sb.has(j)) add(i,j);
        // An existing line break separates two hard lines. Keep the marker
        // uncoloured when it was not changed.
        if (i<endA && /[\r\n\u2028\u2029]/u.test(a[i]) && a[i]===b[j]) {
          add(i,j);
          if (a[i]==='\r' && i+1<endA && a[i+1]==='\n' && b[j+1]==='\n') { i++; j++; }
          add(i+1,j+1);
        }
      }
    }
    let i=0, j=0;
    for (const op of ops) {
      equal(i,j,op.fromA);
      if(op.block)add(op.fromA,op.fromB);
      i=op.toA; j=op.toB;
      if(op.block)add(i,j);
    }
    equal(i,j,a.length);
    add(a.length,b.length);
    return pairs;
  }

  // Split only the painted ranges. Keep diff operations and review IDs
  // intact for navigation, comments, restoration and the comparison model.
  function runs(ops,side,owner){
    const runs=[],other=side==='A'?'B':'A';
    for(const op of ops){
      const key='from'+side,start=op[key],end=op['to'+side];
      if(op.stage||!owner){
        runs.push({...op,stage:op.stage||(op.source==='assistant'?'pending':'first')});
        continue;
      }
      const length=end-start,opposite=op['to'+other]-op['from'+other];
      const size=length||opposite;
      let last;
      for(let i=0;i<Math.max(1,size);i++){
        const peer=op['from'+other]+Math.floor(i*opposite/(size||1));
        const stage=(length&&owner[side][start+i])||(opposite&&owner[other][peer])||owner.fallback;
        if(stage!==last)runs.push({...op,[key]:length?start+i:start,stage});
        last=stage;
      }
    }
    return runs;
  }
  function paint(out,start,end,batch,side,owner) {
    const ops=runs(batch,side,owner);
    // A single source colours the complete sentence. When intents overlap
    // within one sentence, switch colour at the next edit, without gaps.
    // A zero-length counterpart still gets an anchor for an absent sentence.
    let i=0;
    while (i<ops.length) {
      const op=ops[i];
      const from=i===0 ? start : op['from'+side];
      let j=i+1;
      while (j<ops.length && ops[j].stage===op.stage && ops[j].source===op.source && ops[j].id===op.id) j++;
      const to=j===ops.length ? end : ops[j]['from'+side];
      const prev=out[out.length-1];
      // Adjacent manual sentences have no proposal ID. Keep their hit areas
      // separate even when the colour is continuous across the boundary.
      if (op.id && prev && prev.to===from && prev.stage===op.stage && prev.source===op.source && prev.id===op.id) prev.to=to;
      else out.push({from,to,source:op.source,id:op.id,stage:op.stage});
      i=j;
    }
  }

  const breaks = text => (text.match(/\r\n|[\r\n\u2028\u2029]/g)||[]).length;
  function analyze(row,diff,owner) {
    const left=[],right=[],details=[];
    const {a,b}=row;
    if (!diff?.length) return {left,right,details};
    const ops=diff.map(d=>({...d,source:d.source||'manual',
      before:a.slice(d.fromA,d.toA),after:b.slice(d.fromB,d.toB)}));
    const pairs=anchors(a,b,ops);
    // A pending deletion of a user's insertion can leave both sides empty.
    // Keep its review ID and zero-width anchor available to the detail pane.
    if (pairs.length===1) pairs.push([a.length,b.length]);
    let p=0;
    for (let i=1; i<pairs.length && p<ops.length; i++) {
      const [fromA,fromB]=pairs[i-1], [toA,toB]=pairs[i];
      const start=p;
      while (p<ops.length && ops[p].toA<=toA && ops[p].toB<=toB) p++;
      if (p===start) continue;
      const batch=ops.slice(start,p);
      paint(left,fromA,toA,batch,'A',owner);
      paint(right,fromB,toB,batch,'B',owner);
      let detail=details[details.length-1];
      if (!detail || detail.toA!==fromA || detail.toB!==fromB) {
        detail={fromA,fromB,source:batch[0].source,ops:[],addedBreaks:0,removedBreaks:0};
        details.push(detail);
      }
      detail.toA=toA;detail.toB=toB;
      for (const op of batch) {
        if (detail.source!==op.source) detail.source='mixed';
        detail.addedBreaks+=breaks(op.after);
        detail.removedBreaks+=breaks(op.before);
        detail.ops.push(op);
      }
    }
    for (const d of details) {
      d.before=a.slice(d.fromA,d.toA);
      d.after=b.slice(d.fromB,d.toB);
    }
    return {left,right,details};
  }
  // An explicitly selected group can include unchanged parallel lines and
  // end with an added break. Stop the colour there, before the next sentence.
  // Fall back to the character-level comparison for mixed or ambiguous edits.
  function forRow(c,k,context={events:c.edits||[]}) {
    const row=c.rows[k],diff=StudioReview.diff(c,k);
    if(!diff.length)return analyze(row,diff);
    const accepted=new Set(StudioReview.committed(c).decisions.filter(x=>x.status==='accepted').map(x=>x.id));
    for(const p of c.suggestions||[]) {
      if(p.k!==k || !p.note || !p.before || !p.after)continue;
      const pending=diff.some(op=>op.source==='assistant'&&op.id===p.id);
      if(!pending && !accepted.has(p.id))continue;
      const fromA=row.a.indexOf(p.before),fromB=row.b.indexOf(p.after);
      if(fromA<0 || fromB<0 || fromA!==row.a.lastIndexOf(p.before) || fromB!==row.b.lastIndexOf(p.after))continue;
      const toA=fromA+p.before.length,toB=fromB+p.after.length;
      const inside=diff.filter(op=>op.fromA>=fromA && op.toA<=toA && op.fromB>=fromB && op.toB<=toB);
      const first=inside[0],last=inside.at(-1);
      if(!first || first.fromA-fromA!==first.fromB-fromB || toA-last.toA!==toB-last.toB)continue;
      if(inside.some(op=>pending?op.id!==p.id:op.source!=='manual'||op.block))continue;
      diff.splice(diff.indexOf(first),inside.length,{fromA,toA,fromB,toB,
        source:pending?'assistant':'manual',id:p.id,block:true});
    }
    // Accepted proposals disappear from pending and their final diff looks
    // manual. Recover exact surviving edits, including deletion-only anchors,
    // repeated text and edits adjoining a different reviewer's replacement.
    for(const p of c.suggestions||[]){
      if(p.k!==k||!accepted.has(p.id)||diff.some(d=>d.id===p.id))continue;
      const start=p.base===row.a?p.start:row.a.indexOf(p.before);
      if(start<0||!row.a.startsWith(p.before,start)||
         (p.base!==row.a&&start!==row.a.lastIndexOf(p.before)))continue;
      for(const part of StudioReview.changes(p.before,p.after)){
        const fromA=start+part.fromA,toA=start+part.toA;
        const i=diff.findIndex(d=>!d.id&&d.fromA<=fromA&&d.toA>=toA);
        if(i<0)continue;
        const d=diff[i],after=p.after.slice(part.fromB,part.toB);
        const fromB=d.fromB+fromA-d.fromA,toB=fromB+after.length;
        if(toB>d.toB||!row.b.startsWith(after,fromB))continue;
        if(!after&&d.toB!==d.fromB)continue;
        const parts=[];
        if(fromA>d.fromA)parts.push({...d,toA:fromA,toB:fromB});
        parts.push({fromA,toA,fromB,toB,source:'manual',id:p.id,block:true});
        if(toA<d.toA||toB<d.toB)parts.push({...d,fromA:toA,fromB:toB});
        diff.splice(i,1,...parts);
      }
    }
    const rounds=new Map(StudioReview.pending(c).filter(p=>p.k===k).map(p=>[p.id,p.round]));
    const owner=diff.some(op=>!op.id)?globalThis.StudioManual?.ownership(row,k,context):null;
    for(const op of diff){
      if(op.id)op.stage=accepted.has(op.id)?'second':rounds.get(op.id)===2?'first':'pending';
    }
    return analyze(row,diff,owner);
  }
  return {analyze,forRow};
})();

;
// Keep one native textarea per paragraph for IME, selection and cross-line edits.
// The mirror draws only the diff backgrounds while typing. All outside offsets
// and text values (including editor copy/paste) refer to the original UTF-16.
globalThis.StudioLines=(()=>{
 'use strict';
 const sessions=new WeakMap(), mounted=new WeakSet();
 const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
 const attr=s=>esc(s).replaceAll('\r','&#13;').replaceAll('\n','&#10;');
 const sourceClass=s=>s==='assistant'?'le-assistant':'le-manual';
 function mark(change,from,to){
  // A hard break splits one coloured sentence into several spans. Retain
  // the full interval so all of them point to the same manual edit.
  return ' data-stage="'+change.stage+'" data-from="'+from+'" data-to="'+to+'"'+
   (change.from===from&&change.to===to?'':' data-range-from="'+change.from+'" data-range-to="'+change.to+'"')+
   (change.id==null?'':' data-review-id="'+attr(change.id)+'"')
 }
 // Use two actual ideographic spaces in the native editor's display string.
 // A CSS feature query cannot tell us whether "each-line" works in a textarea.
 // Existing leading spaces are represented by the same slot without changing
 // them in the source. A browser soft wrap never creates a slot.
 const indentChars='\u3000\u3000';
 const leading=/[^\S\r\n\u2028\u2029]|[\u200B\u2060]/u;
 function layout(raw,kind){
  const slots=[];
  let display='',start=0;
  function gap(from,at){
   let after=at;
   const spacer=kind==='title'?'':indentChars;
   if(spacer)while(after<raw.length&&leading.test(raw[after]))after++;
   display+=raw.slice(start,from)+(from===at?'':'\n');
   slots.push({from,at,after,start:display.length,end:display.length+spacer.length,spacer});
   display+=spacer;start=after
  }
  if(kind!=='title')gap(0,0);
  for(const m of raw.matchAll(/\r\n|[\r\n\u2028\u2029]/g))gap(m.index,m.index+m[0].length);
  return {raw,kind,slots,display:display+raw.slice(start)}
 }
 function toRaw(state,offset){
  let n=offset;
  for(const p of state.slots){
   if(p.start>offset)break;
   if(offset<p.end)return p.at;
   n+=(p.after-p.at)-(p.end-p.start)+Math.max(0,p.at-p.from-1)
  }
  return Math.max(0,Math.min(n,state.raw.length))
 }
 function toView(state,offset){
  let n=offset;
  for(const p of state.slots){
   if(p.at>offset)break;
   if(offset<=p.after)return p.end;
   n+=(p.end-p.start)-(p.after-p.at)-Math.max(0,p.at-p.from-1)
  }
  return n
 }
 // A comment paints only the presentation mirror. Keep the underlying
 // raw string, native input, layout slots and review identifiers untouched.
 function mirrored(state,ranges=[],notes=[]){
  const {raw,slots}=state;
  const keysAt=new Map(),pins=new Map(),leaders=[];
  const add=(map,at,key)=>{
   if(!map.has(at))map.set(at,[]);
   if(!map.get(at).includes(key))map.get(at).push(key)
  };
  for(const {key,from,to,leading} of notes){
   if(leading)leaders.push(key);
   if(from===to&&!leading)add(pins,from,key);
   for(let i=from;i<to;i++)add(keysAt,i,key)
  }
  const noteAttrs=(keys,a,b)=>' data-note-from="'+a+'" data-note-to="'+b+
   '" data-note-keys="'+attr(JSON.stringify(keys))+'"';
  function fragment(a,b){
   if(!notes.length)return esc(raw.slice(a,b));
   let piece='';
   for(let i=a;i<b;){
    const start=i,keys=keysAt.get(i++);
    while(i<b&&String(keysAt.get(i))===String(keys))i++;
    const text=esc(raw.slice(start,i));
    piece+=keys?'<span class="le-note"'+noteAttrs(keys,start,i)+'>'+text+'</span>':text
   }
   return piece
  }
  const rangesAt=new Map(),anchors=new Map();
  for(const change of ranges){
   const a=Math.max(0,change.from),b=Math.min(raw.length,change.to);
   if(a===b)add(anchors,a,change);
   for(let i=a;i<b;i++)rangesAt.set(i,change)
  }
  function anchor(at){
   const changes=anchors.get(at)||[];
   const keys=pins.get(at);
   const pin=keys?'<span aria-hidden="true" class="le-note le-pin"'+noteAttrs(keys,at,at)+'></span>':'';
   return pin+changes.map(change=>'<span aria-hidden="true" class="le-anchor '+sourceClass(change.source)+'"'+mark(change,at,at)+'></span>').join('')
  }
  let result='',slot=0;
  for(let i=0;i<=raw.length;){
   const gap=slots[slot];
   if(gap&&i===gap.from){
    slot++;
    let marker;
    for(let j=gap.from;!marker&&j<gap.after;j++)marker=rangesAt.get(j);
    const style=marker?' le-break '+sourceClass(marker.source):'';
    // Keep the deletion marker at the end of a line even when all its
    // characters were removed and the next item is another line break.
    if(gap.from!==gap.at)result+=anchor(gap.from)+'\n';
    const end=gap.from===gap.at?gap.after:gap.at;
    const keys=new Set(gap.from===gap.at?leaders:[]);
    for(let j=gap.from;j<gap.after;j++)for(const key of keysAt.get(j)||[])keys.add(key);
    const offsets=(marker?mark(marker,gap.from,end):'')+(keys.size?noteAttrs([...keys],gap.from,end):'');
    result+='<span aria-hidden="true" class="le-indent'+style+(keys.size?' le-note':'')+'"'+offsets+'>'+gap.spacer+'</span>';
    for(let j=gap.at;j<gap.after;j++)result+=anchor(j);
    i=gap.after;continue
   }
   result+=anchor(i);
   if(i===raw.length)break;
   const change=rangesAt.get(i);
   const start=i++;
   while(i<raw.length&&i!==slots[slot]?.from&&!anchors.has(i)&&!pins.has(i)&&rangesAt.get(i)===change)i++;
   const text=fragment(start,i);
   result+=change?'<span class="le-text '+sourceClass(change.source)+'"'+mark(change,start,i)+'>'+text+'</span>':text
  }
  return result
 }
 function html({text='',ranges=[],k,prefix,editable,label}){
  const kind=k===0?'title':prefix?'list':'body';
  const view=layout(text,kind);
  // HTML parsers remove one initial LF immediately after a textarea start tag.
  const initial=ranges.length?' data-ranges="'+attr(JSON.stringify(ranges.map(({from,to,source,id,stage})=>({from,to,source,id,stage}))))+'"':'';
  const control=editable?'<textarea rows="1" spellcheck="false" autocomplete="off" autocapitalize="off" class="le-input" aria-label="'+attr(label||'修改稿')+'"'+initial+'>\n'+esc(view.display)+'</textarea>':'';
  return '<span class="passage le-passage" data-kind="'+kind+'" data-raw="'+attr(text)+'">'+
   control+'<span class="le-mirror"'+(editable?' aria-hidden="true"':initial)+'>'+mirrored(view,ranges)+'</span></span>'
 }
 function session(p){
  if(!sessions.has(p)){
   const view=layout(p.dataset.raw,p.dataset.kind);
   delete p.dataset.raw;
   const ranges=JSON.parse(p.querySelector('[data-ranges]')?.dataset.ranges||'[]');
   sessions.set(p,{view,ranges,notes:[],undo:[],redo:[],before:null,composition:null,composing:false})
  }
  return sessions.get(p)
 }
 function value(p){
  const s=session(p);
  return s.composition?.preview??s.view.raw
 }
 // A native textarea overlays the coloured spans. Read their individual line
 // boxes without hiding the input, moving focus or changing the selection.
 function hit(event,p=event.target?.closest?.('.le-passage'),ranges){
  if(!p||event.shiftKey||event.isComposing||sessions.get(p)?.composing)return null;
  const field=p.querySelector('.le-input');
  if(field?field.selectionStart!==field.selectionEnd:p.ownerDocument?.getSelection?.()?.isCollapsed===false)return null;
  const k=Number(p.closest('.row')?.dataset.row);
  const selector='.le-text,.le-break,.le-anchor';
  function result(element){
   const {reviewId:id,from,to,rangeFrom,rangeTo}=element.dataset;
   const source=element.classList.contains('le-assistant')?'assistant':'manual';
   return {k,id,source,from:+(rangeFrom??from),to:+(rangeTo??to),element}
  }
  const target=event.target?.closest?.(selector);
  const hits=new Set(target?[target]:[]);
  const collect=()=>[...hits].map(result);
  const {clientX:x,clientY:y}=event;
  const marks=Array.from(p.querySelectorAll(selector));
  let measured=false;
  if(Number.isFinite(x)&&Number.isFinite(y)){
   for(const m of marks)for(const r of m.getClientRects?.()||[]){
    if(r.bottom<=r.top)continue;
    measured=true;
    if(y<r.top||y>=r.bottom)continue;
    // Empty spans paint their deletion / title line break via ::before.
    const anchor=m.classList.contains('le-anchor');
    const pad=r.left===r.right?(r.bottom-r.top)*(anchor ? .125 : .6):0;
    if(x>=r.left-pad&&x<r.right+(anchor?pad:0))hits.add(m)
   }
  }
  // Never snap a click in uncoloured space to a nearby caret position.
  if(hits.size||measured||!field)return collect();
  const s=session(p),pos=toRaw(s.view,field.selectionStart);
  for(const m of marks)if(+m.dataset.from===pos||(+m.dataset.from<pos&&pos<+m.dataset.to)||
    (m.classList.contains('le-break')&&+m.dataset.to===pos))hits.add(m);
  if(hits.size)return collect();
  return (ranges||s.ranges).filter(r=>r.from===pos||(r.from<pos&&pos<r.to)).map(r=>({k,...r,element:null}))
 }
 function paint(p,{text,ranges}){
  const s=session(p);
  if(!s.composing&&s.view.raw!==text){
   // Only an external replacement (e.g. declining a suggestion) changes
   // s.view here. User typing and ordinary highlight clicks retain history.
   const old=s.view,next=s.view=layout(text,p.dataset.kind);
   s.undo.length=s.redo.length=0;s.before=null;
   const field=p.querySelector('.le-input');
   if(field&&field.value!==next.display){
    const sel=selection(field),a=old.display,b=next.display;
    let start=0,end=a.length,after=b.length;
    while(start<Math.min(end,after)&&a[start]===b[start])start++;
    while(end>start&&after>start&&a[end-1]===b[after-1]){end--;after--}
    const map=n=>toView(next,toRaw(next,n<=start?n:n>=end?n-end+after:Math.min(n,after)));
    field.value=b;
    restoreSelection(field,{a:map(sel.a),b:map(sel.b),d:sel.d});
    if(field.scrollTop)field.scrollTop=0
   }
  }
  if(!s.composing){
   s.ranges=ranges||[];
   p.querySelector('.le-mirror').innerHTML=mirrored(s.view,ranges,s.notes)
  }
 }
 function annotate(p,notes){
  const s=session(p);
  if(s.composing||JSON.stringify(notes)===JSON.stringify(s.notes))return;
  s.notes=notes;
  p.toggleAttribute('data-has-notes',!!notes.length);
  p.querySelector('.le-mirror').innerHTML=mirrored(s.view,s.ranges,notes)
 }
 function noteHit(event){
  const p=event.target.closest?.('.le-passage');
  if(!p||event.isComposing||event.shiftKey||event.metaKey||event.ctrlKey||event.altKey||sessions.get(p)?.composing)return null;
  const field=p.querySelector('.le-input');
  if(field?field.selectionStart!==field.selectionEnd:!document.getSelection()?.isCollapsed)return null;
  const keys=new Set();
  let element;
  function add(mark){
   element??=mark;
   for(const key of JSON.parse(mark.dataset.noteKeys))keys.add(key)
  }
  const direct=event.target.closest('.le-note');
  if(direct)add(direct);
  // Pins can overlap each other and the start of another underlined run.
  const {clientX:x,clientY:y}=event;
  let measured=false;
  const marks=p.querySelectorAll('.le-note');
  for(const mark of marks)for(const rect of mark.getClientRects()){
   if(!rect.height)continue;
   measured=true;
   const pad=rect.width?0:rect.height*.28;
   if(x>=rect.left-pad&&x<rect.right+pad&&y>=rect.top&&y<=rect.bottom+3)add(mark)
  }
  if(!measured&&field){
   const n=toRaw(session(p).view,field.selectionStart);
   for(const m of marks)if(n>=+m.dataset.noteFrom&&(n<+m.dataset.noteTo||
      n===+m.dataset.noteTo&&m.matches('.le-indent,.le-pin')))add(m);
  }
  return element?{element,keys}:null
 }
 function focus(p){p.querySelector('.le-input')?.focus({preventScroll:true})}
 function selection(t){
  return {a:t.selectionStart,b:t.selectionEnd,d:t.selectionDirection}
 }
 function snap(t,s){
  return {view:s.view,sel:selection(t)}
 }
 function restoreSelection(t,{a,b,d}){t.setSelectionRange(a,b,d||'none')}
 // Resolve the native splice against the pre-input view. Only padding belonging
 // to unchanged text gets stripped, never user-inserted spaces, tabs or LF.
 function readSplice(old,input,before){
  const a=old.display,b=input.value;
  let i=0,x=a.length,y=b.length;
  if(before && b.startsWith(a.slice(0,before.a)) && b.endsWith(a.slice(before.b)) &&
     b.length>=before.a+a.length-before.b){
   i=before.a;x=before.b;y=b.length-a.length+x
  }else{
   const limit=Math.min(a.length,b.length,input.selectionStart??b.length);
   while(i<limit&&a[i]===b[i])i++;
   while(x>i&&y>i&&a[x-1]===b[y-1]){x--;y--}
  }
  let start=toRaw(old,i),end=toRaw(old,x);
  const inserted=b.slice(i,y);
  if(x>i&&!inserted&&a.length>b.length){
   const gap=old.slots.find(p=>p.at>0&&i>=p.start&&x<=p.end);
   // At the start of a visually indented line a single backspace joins the
   // lines, even if the user had split immediately before existing spaces.
   if(gap){start=gap.from;end=gap.at}
  }
  const raw=old.raw.slice(0,start)+inserted+old.raw.slice(end);
  const map=n=>n<i?toRaw(old,n):n<=y?start+n-i:toRaw(old,n-y+x)+inserted.length-(end-start);
  const sel=selection(input);
  return {raw,start,end,sel:{a:map(sel.a),b:map(sel.b),d:sel.d}}
 }
 // Keep prior accepted and pending highlights visible behind native IME text.
 // The current composition is transient until the browser commits it.
 function duringComposition(s,part){
  const shift=part.raw.length-s.view.raw.length;
  const ranges=[];
  for(const r of s.ranges){
   if(r.to<=part.start)ranges.push(r);
   else if(r.from>=part.end)ranges.push({...r,from:r.from+shift,to:r.to+shift});
   else{
    if(r.from<part.start)ranges.push({...r,to:part.start});
    if(r.to>part.end)ranges.push({...r,from:part.end+shift,to:r.to+shift})
   }
  }
  return mirrored(layout(part.raw,s.view.kind),ranges)
 }
 function remember(s,item){
  s.undo.push(item);
  if(s.undo.length>128)s.undo.shift();
  s.redo.length=0
 }
 function mount(container,{onInput,onBlur}){
  if(mounted.has(container))return;
  mounted.add(container);
  function listen(name,fn){
   container.addEventListener(name,event=>{
    const t=event.target;
    if(!t.classList?.contains('le-input'))return;
    const p=t.closest('.le-passage');
    if(!p)return;
    fn(event,t,p,session(p))
   })
  }
  function history(t,p,s,back){
   const items=back?s.undo:s.redo;
   if(!items.length)return;
   const item=items.pop();
   (back?s.redo:s.undo).push(snap(t,s));
   s.view=item.view;s.before=null;
   t.value=s.view.display;
   restoreSelection(t,item.sel);
   onInput(p,s.view.raw,false)
  }
  function apply(t,p,s,prior){
   const old=s.view,part=readSplice(old,t,prior?.sel);
   s.composing=false;s.composition=null;s.before=null;
   if(part.raw!==old.raw)remember(s,prior||{view:old,sel:selection(t)});
   const view=s.view=layout(part.raw,p.dataset.kind);
   if(t.value!==view.display)t.value=view.display;
   const a=toView(view,part.sel.a),b=toView(view,part.sel.b);
   if(t.selectionStart!==a||t.selectionEnd!==b)restoreSelection(t,{a,b,d:part.sel.d});
   onInput(p,view.raw,false);
   // The mirror sets the textarea's height. During the input event the old
   // height can have caused the native text layer to scroll ahead of it.
   if(t.scrollTop)t.scrollTop=0
  }
  listen('focusin',(e,t,p,s)=>{s.before=null;fixCaret(e,t,p,s)});
  listen('beforeinput',(e,t,p,s)=>{
   if(s.composing||e.isComposing)return;
   if(e.cancelable&&['historyUndo','historyRedo'].includes(e.inputType)){
    e.preventDefault();history(t,p,s,e.inputType==='historyUndo');return
   }
   s.before=snap(t,s)
  });
  listen('compositionstart',(_e,t,_p,s)=>{
   s.composing=true;s.composition={initial:snap(t,s)}
  });
  listen('input',(e,t,p,s)=>{
   if(e.isComposing||s.composing){
    if(!s.composition)s.composition={initial:s.before};
    s.composing=true;
    const part=readSplice(s.view,t,s.composition.initial?.sel);
    s.composition.preview=part.raw;
    p.querySelector('.le-mirror').innerHTML=duringComposition(s,part);
    onInput(p,part.raw,true);
    return
   }
   apply(t,p,s,s.before)
  });
  listen('compositionend',(_e,t,p,s)=>{if(s.composing)apply(t,p,s,s.composition?.initial)});
  listen('focusout',(_e,t,p,s)=>{
   if(s.composing)apply(t,p,s,s.composition?.initial);
   onBlur?.(p)
  });
  listen('keydown',(e,t,p,s)=>{
   if(s.composing||e.isComposing)return;
   if((e.ctrlKey||e.metaKey)&&!e.altKey&&/^[zy]$/i.test(e.key)){
    e.preventDefault();history(t,p,s,e.key.toLowerCase()==='z'&&!e.shiftKey);return
   }
   if(e.altKey||e.metaKey||e.ctrlKey||e.shiftKey||t.selectionStart!==t.selectionEnd)return;
   const n=t.selectionStart;
   for(const slot of s.view.slots){
    if(slot.start===slot.end)continue;
    if(e.key==='ArrowLeft'&&n===slot.end){
     e.preventDefault();
     const at=slot.at===0?slot.end:slot.start-1;
     t.setSelectionRange(at,at);return
    }
    if(e.key==='ArrowRight'&&n===slot.start-1){
     e.preventDefault();t.setSelectionRange(slot.end,slot.end);return
    }
   }
  });
  function fixCaret(_e,t,_p,s){
   if(s.composing||t.selectionStart!==t.selectionEnd)return;
   const pos=t.selectionStart;
   const next=toView(s.view,toRaw(s.view,pos));
   if(pos!==next)t.setSelectionRange(next,next)
  }
  listen('pointerup',fixCaret);
  listen('keyup',fixCaret);
  for(const evt of ['copy','cut'])listen(evt,(e,t,p,s)=>{
   if(s.composing||!e.clipboardData||t.selectionStart===t.selectionEnd)return;
   const a=toRaw(s.view,t.selectionStart),b=toRaw(s.view,t.selectionEnd);
   e.preventDefault();
   e.clipboardData.setData('text/plain',s.view.raw.slice(a,b));
   if(evt==='cut'&&a!==b){
    const prior=snap(t,s);
    t.setRangeText('',prior.sel.a,prior.sel.b,'start');
    apply(t,p,s,prior)
   }
  })
 }
 return {html,mount,paint,value,focus,hit,annotate,noteHit,
   toViewOffset:(p,n)=>toView(session(p).view,n),
   toRawOffset:(p,n)=>toRaw(session(p).view,n)}
})();

;
// Private figures arrive only inside the authenticated book. Recreate
// primitives, never parse markup or allow links, styles, events or paint URLs.
const StaticArt=(()=>{
 const tags=new Set('g path circle rect text title desc line'.split(' '));
 const attrs=new Set('width height viewBox x y x1 x2 y1 y2 r rx cx cy d fill stroke stroke-width stroke-linecap font-family font-size font-weight letter-spacing text-anchor transform'.split(' '));
 function draw(fig){
  if(!fig.art?.tree)return null;
  let remaining=500;
  function make([tag,props,text,children],depth){
   if(--remaining<0||depth>8||!(depth?tags.has(tag):tag==='svg'))throw Error();
   const el=document.createElementNS('http://www.w3.org/2000/svg',tag);
   for(const [key,value] of Object.entries(props)){
    if(!attrs.has(key)||typeof value!=='string')throw Error();
    if((key==='fill'||key==='stroke')&&!/^(none|#[a-f0-9]{6})$/i.test(value))throw Error();
    el.setAttribute(key,value)
   }
   if(text)el.textContent=text;
   for(const child of children)el.append(make(child,depth+1));
   return el
  }
  try{
   const svg=make(fig.art.tree,0);
   if(!svg.hasAttribute('viewBox')||!svg.querySelector('text'))return null;
   const wrap=document.createElement('figure');
   wrap.className='book-figure static-art';
   wrap.append(svg);
   return wrap
  }catch{return null}
 }
 // Only visible SVG text can stand in for prose. Ignore title/description
 // metadata and allow the diagram to reorder labels or wrap their text.
 function covers(art,rows){
  const svg=art?.querySelector('svg');
  const box=svg?.viewBox.baseVal;
  if(!box||box.width<=0||box.height<=0)return false;
  const words=s=>s.normalize('NFC').match(/[\p{L}\p{M}\p{N}]+/gu)||[];
  let ink=[...svg.querySelectorAll('text')].flatMap(t=>words(t.textContent)).join('');
  for(const word of rows.flatMap(words).sort((a,b)=>b.length-a.length)){
   const at=ink.indexOf(word);
   if(at<0)return false;
   ink=ink.slice(0,at)+ink.slice(at+word.length);
  }
  return true
 }
 function range(fig){
  const {start,end,expected}=fig.replaceRows||{};
  if(!Number.isInteger(start)||start<1||!Number.isInteger(end)||end<start||
     ![start,start-1].includes(fig.k)||!Array.isArray(expected)||expected.length!==end-start+1||
     !expected.every(t=>typeof t==='string'&&t.trim()))return null;
  return fig.replaceRows
 }
 function replacement(fig){
  const link=ch?.suggestions?.find(p=>p.requiresFigure===fig.id);
  if(!link){
   if(!fig.replaceRows)return null;
   const art=draw(fig),spec=range(fig);
   if(spec&&covers(art,spec.expected))return art;
   const unavailable=document.createElement('figure');
   unavailable.className='book-figure figure-fallback';
   unavailable.textContent='图示暂不可用，已保留正文。';
   return unavailable;
  }
  const art=draw(fig);
  if(art&&(!fig.lead||(link.fallbackAfter?.startsWith(fig.lead+'\n')&&
     covers(art,[link.fallbackAfter.slice(fig.lead.length)]))))return art;
  if(!fig.lead&&!fig.art&&Array.isArray(fig.items)&&fig.items.length&&fig.items.every(i=>i?.label&&i.text))return null;
  const fallback=document.createElement('figure');
  fallback.className='book-figure figure-fallback';
  fallback.textContent=link.fallbackAfter.slice(link.after.length);
  return fallback;
 }
 function place(row,slot,fig,c){
  const line=row.querySelector('.line');
  if(slot.querySelector('.static-art')){
   if(fig.lead){
    const link=c.suggestions.find(p=>p.requiresFigure===fig.id);
    if(link?.fallbackAfter?.startsWith(fig.lead+'\n')&&!c.rows[link.k].b.startsWith(fig.lead)){
     const lead=document.createElement('p');
     lead.className='figure-lead';lead.textContent=fig.lead;
     slot.prepend(lead);
    }
   }
   if(c.id==='01'&&fig.k===8&&fig.id==='fig-01-truths'){
    line.before(slot);return
   }
   if(c.id==='04'&&fig.k===33&&fig.id==='fig-04-merit'){
    const {lead,variants}=fig.art,full=c.rows[fig.k].b;
    if(lead&&Array.isArray(variants)&&variants.includes(full)&&full.startsWith(lead)){
     const preview=document.createElement('div'),button=document.createElement('button');
     preview.className='art-lead';
     for(const part of lead.split('\n')){
      const block=document.createElement('div');block.textContent=part;preview.append(block)
     }
     button.type='button';button.textContent='展开全文并编辑';
     button.onclick=()=>{reveal(row);StudioLines.focus(line.querySelector('.passage'))};
     preview.append(button);line.before(preview)
    }
   }
  }
  row.append(slot)
 }
 // Keep both sides indexed by their original row numbers. Only the right
 // side folds. Paired wrappers let scroll alignment use one group height.
 function foldRows(c,fig){
  const spec=range(fig);
  if(!spec||!figureSlot(fig.id)?.querySelector('.static-art'))return;
  const {start,end,expected}=spec;
  const inside=p=>p.k>=start&&p.k<=end;
  if(expected.some((text,i)=>c.rows[start+i]?.b!==text||c.rows[start+i].a!==text)||
     StudioReview.pending(c).some(inside)||StudioReview.conflicts(c).some(inside)||
     c.figures.some(f=>f!==fig&&inside(f)))return;
  const pairs=[l,r].map(pane=>Array.from({length:end-fig.k+1},(_,i)=>
    pane.querySelector('[data-row="'+(fig.k+i)+'"]')));
  if(pairs.some((rows,j)=>rows.some((el,i)=>!el||el.parentElement!==[l,r][j]||
    (i&&rows[i-1].nextElementSibling!==el))))return;
  for(const rows of pairs){
   const group=document.createElement('div');
   group.className='figure-records';
   rows[0].before(group);group.append(...rows);
   if(!r.contains(group))continue;
   const button=document.createElement('button');
   button.type='button';button.className='figure-expand';button.textContent='展开原文并编辑';
   const contents=rows.slice(start-fig.k);
   rows[0].append(button);
   const show=()=>{
    for(const row of contents){
     row.hidden=false;
     row.classList.remove('figure-folded');
    }
    button.remove();folded.delete(group);align();
   };
   folded.set(group,show);
   button.onclick=()=>{show();StudioLines.focus(contents[0].querySelector('.passage'))};
   for(const row of contents){
    if(row===rows[0])row.classList.add('figure-folded');
    else row.hidden=true;
   }
  }
 }
 const folded=new WeakMap();
 function reveal(row){
  folded.get(row.closest('.figure-records'))?.();
  const preview=row.querySelector('.art-lead');
  if(preview){preview.remove();align()}
 }
 function revealQuote(pos){
  if(pos.side!=='b')return;
  for(let i=pos.k;i<=pos.endK;i++){
   const row=r.querySelector('[data-row="'+i+'"]');
   if(row)reveal(row);
  }
 }
 return {draw,place,reveal,replacement,range,foldRows,revealQuote}
})();

;
// Shared by the editor and reader. Captions and terms are real text, with
// no data, review state or manuscript-editing behaviour in this renderer.
globalThis.StudioFigures=(()=>{
 'use strict';
 function node(tag,style,text){
  const el=document.createElement(tag);
  el.className=style;
  if(text!=null)el.textContent=text;
  return el
 }
 function render(fig){const art=StaticArt.replacement(fig)||StaticArt.draw(fig);if(art)return art;const {title,layout,items}=fig;
  const type=['grid','pair','trio','rows'].includes(layout)?layout:'rows';
  const four=type==='grid'&&items.length===4;
  const figure=node('figure','book-figure bf-'+type+(four?' bf-four':''));
  const heading=node('figcaption','bf-caption');
  heading.append(node('span','bf-title',title));
  const list=node('div','bf-items');
  list.setAttribute('role','list');
  for(const term of items){
   const entry=node('div','bf-term');
   entry.setAttribute('role','listitem');
   const word=node('span','bf-label',term.label);
   if([...term.label].length>5)word.classList.add('bf-long');
   const pali=term.pali&&node('span','bf-pali',term.pali);
   if(pali)pali.lang='pi-Latn';
   if(type==='grid'&&pali)entry.append(pali);
   entry.append(word);
   if(type!=='grid'&&pali)entry.append(pali);
   if(term.text)entry.append(node('span','bf-text',term.text));
   list.append(entry)
  }
  figure.append(heading,list);
  return figure
 }
 return Object.freeze({render})
})();

;
// Annotation coordinates are offsets into row text. The editor owns the only
// conversion to and from display spacing, numbering and mirrored highlights.
globalThis.StudioSelection=(()=>{
 'use strict';
 const pane=side=>document.getElementById(side==='a'?'left':'right');
 const passage=(side,k)=>pane(side)?.querySelector('.row[data-row="'+k+'"] .le-passage');
 const rowOf=p=>Number(p.closest('.row').dataset.row);
 const sideOf=p=>p.closest('#left')?'a':p.closest('#right')?'b':null;
 const line=(ch,i,side)=>ch.rows[i][side]??'';
 const element=(tag,cls,text)=>{
   const node=document.createElement(tag);
   node.className=cls;
   if(text!==undefined)node.textContent=text;
   return node;
 };
 function context(ch,{side,k,start,endK,end}){
   return {
     contextBefore:[...line(ch,k,side).slice(0,start)].slice(-24).join(''),
     contextAfter:[...line(ch,endK,side).slice(end)].slice(0,24).join('')
   };
 }
 function valid(ch,{side,k,start,endK,end}){
   return ch&&['a','b'].includes(side)&&[k,start,endK,end].every(n=>Number.isSafeInteger(n)&&n>=0)
    && k<=endK&&endK<ch.rows.length&&(k!==endK||start<end);
 }
 function excerpt(ch,range){
   if(!valid(ch,range))return null;
   const {side,k,start,endK,end}=range,lines=[];
   if(start>line(ch,k,side).length||end>line(ch,endK,side).length)return null;
   for(let i=k;i<=endK;i++){
     const text=line(ch,i,side);
     lines.push(text.slice(i===k?start:0,i===endK?end:text.length));
   }
   return lines.join('\n');
 }
 // Never search unrelated paragraphs or silently snap to a nearby sentence.
 // A repeated passage needs matching surrounding text, even at its old offset.
 function resolveExact(ch,note){
   if(!valid(ch,note)||typeof note.quote!=='string'||!note.quote)return null;
   const {k,endK,side,quote,contextBefore:before,contextAfter:after}=note;
   const first=line(ch,k,side),last=line(ch,endK,side);
   const span=ch.rows.slice(k,endK+1).map(row=>row[side]??'').join('\n');
   const lastAt=span.length-last.length;
   const hits=[];
   for(let start=span.indexOf(quote);start>=0&&start<=first.length;start=span.indexOf(quote,start+1)){
     const end=start+quote.length-lastAt;
     if(end<0||end>last.length)continue;
     const left=typeof before==='string'&&(before?first.slice(0,start).endsWith(before):start===0);
     const right=typeof after==='string'&&(after?last.slice(end).startsWith(after):end===last.length);
     hits.push({range:{side,k,start,endK,end,quote},score:Number(left)+Number(right)});
   }
   const exact=hits.filter(h=>h.score===2);
   if(exact.length===1)return exact[0].range;
   if(hits.length!==1)return null;
   // A repeated phrase can be the only survivor after its neighbour was
   // removed. A single matching boundary no longer identifies that phrase.
   if(before?.includes(quote)||after?.includes(quote))return null;
   const {range,score}=hits[0];
   if(score===0&&!(range.start===note.start&&range.end===note.end&&before==null&&after==null))return null;
   return range;
 }
 // Resolve the same quote after reflow. Track UTF-16 positions instead
 // of indexing by Unicode scalar, since a native selection uses UTF-16.
 const flat=s=>s.replace(/[\r\n\u2028\u2029]/g,'');
 function flattened(raw){
   let text='';
   const at=[];
   for(let i=0;i<raw.length;i++)if(!/[\r\n\u2028\u2029]/.test(raw[i])){at.push(i);text+=raw[i]}
   return {text,at}
 }
 function resolve(ch,note){
   const exact=resolveExact(ch,note);
   if(exact)return exact;
   if(!valid(ch,note)||typeof note.quote!=='string')return null;
   const {side,k,endK,contextBefore,contextAfter}=note;
   if(typeof contextBefore!=='string'||typeof contextAfter!=='string')return null;
   const quote=flat(note.quote);
   if(!quote)return null;
   // A definition replaced by a figure can still be cited verbatim in
   // the original. Keep the event and quote intact and disclose the new side.
   if(side==='b'&&k===endK){
     const a=line(ch,k,'a'),at=a.indexOf(quote);
     const link=ch.suggestions?.find(p=>p.k===k&&p.requiresFigure&&p.base===a&&
       typeof p.fallbackAfter==='string'&&p.fallbackAfter.startsWith(p.after)&&
       flat(p.fallbackAfter.slice(p.after.length)).includes(quote)&&at>=p.start&&at+quote.length<=p.start+p.before.length);
     if(link&&at>=0&&at===a.lastIndexOf(quote)&&!flat(line(ch,k,'b')).includes(quote))
       return {side:'a',k,endK,start:at,end:at+quote.length,quote:note.quote,originalReference:true};
   }
   const left=flat(contextBefore),right=flat(contextAfter);
   const first=flattened(line(ch,k,side)),last=k===endK?first:flattened(line(ch,endK,side));
   const full=ch.rows.slice(k,endK+1).map(r=>flat(r[side]??'')).join('');
   const leftOK=n=>left?first.text.slice(0,n).endsWith(left):n===0;
   const rightOK=n=>right?last.text.slice(n).startsWith(right):n===last.text.length;
   const start=full.indexOf(quote),end=start+quote.length-full.length+last.text.length;
   if(start>=0){
     if(start!==full.lastIndexOf(quote)||start>first.text.length||end<0||
        (!leftOK(start)&&!rightOK(end))||left.includes(quote)||right.includes(quote))return null;
     const from=first.at[start]??line(ch,k,side).length,to=end?last.at[end-1]+1:0;
     return {side,k,endK,start:from,end:to,quote:note.quote}
   }
   // For a rewritten selection, require the original text, recorded
   // context and the exact replacement supplied by the chapter's proposal.
   // Do not approximate user edits or score partial sentence matches.
   if(side!=='b'||k!==endK)return null;
   const original=line(ch,k,'a');
   if(original.slice(note.start,note.end)!==note.quote||original.indexOf(note.quote)!==original.lastIndexOf(note.quote))return null;
   const check=context(ch,{...note,side:'a'});
   if(check.contextBefore!==contextBefore||check.contextAfter!==contextAfter)return null;
   const inside=(ch.suggestions||[]).filter(p=>p.k===k&&p.base===original&&p.start>=note.start&&
     p.start+p.before.length<=note.end&&original.startsWith(p.before,p.start)).sort((a,b)=>b.start-a.start);
   if(!inside.length)return null;
   let expected=note.quote,bound=note.end;
   for(const proposal of inside){
     if(proposal.start+proposal.before.length>bound)return null;
     const pos=proposal.start-note.start;
     expected=expected.slice(0,pos)+proposal.after+expected.slice(pos+proposal.before.length);
     bound=proposal.start;
   }
   const matched=flat(expected);
   if(!matched)return null;
   const x=full.indexOf(matched),y=x+matched.length;
   if(x<0||x!==full.lastIndexOf(matched)||!leftOK(x)||!rightOK(y))return null;
   return {side,k,endK,start:first.at[x],end:first.at[y-1]+1,quote:note.quote}
 }
 // Build the visible comment spans from published cards only. The native
 // field is never replaced. The mirror receives coordinates and opaque IDs,
 // never the text of a comment or a user's name.
 function annotate(ch,analyses,comments,selections){
   const targets=new Map();
   const mark=(side,k,from,to,key,leading=false)=>{
     const p=passage(side,k);
     if(!p||from<0||to<from||to>line(ch,k,side).length)return;
     if(!targets.has(p))targets.set(p,[]);
     targets.get(p).push({key,from,to,leading})
   };
   for(const item of selections){
     const pos=item.pos;
     if(!pos)continue;
     for(let k=pos.k;k<=pos.endK;k++)mark(pos.side,k,k===pos.k?pos.start:0,
       k===pos.endK?pos.end:line(ch,k,pos.side).length,item.key,k!==pos.k);
   }
   for(const {target,key,k} of comments){
     if(!target||!ch.rows[k])continue;
     const {manual,figure,id}=target;
     // A figure has its own ID and controls. It does not annotate its host paragraph.
     if(figure)continue;
     if(!manual){
       for(const [side,marks] of [['a',analyses[k]?.left],['b',analyses[k]?.right]]){
         for(const r of marks||[])if(r.id===id)mark(side,k,r.from,r.to,key)
       }
       continue
     }
     if(manual.canceled||!manual.ops||!analyses[k]?.right?.some(r=>!r.id&&r.source==='manual'))continue;
     // After a later edit, reattach only fragments uniquely identifiable
     // in this exact row. Undone edits retain their cards without a mark.
     function project(side,raw,from,to){
       const current=line(ch,k,side);
       if(raw===current)return {start:from,end:to};
       if(from===to){
         const before=raw.slice(Math.max(0,from-12),from),after=raw.slice(to,to+12);
         const sample=before+after,at=current.indexOf(sample);
         if(!sample||at<0||at!==current.lastIndexOf(sample))return null;
         return {start:at+before.length,end:at+before.length}
       }
       return resolveExact(ch,{k,endK:k,side,start:from,end:to,quote:raw.slice(from,to),
         contextBefore:[...raw.slice(0,from)].slice(-24).join(''),contextAfter:[...raw.slice(to)].slice(0,24).join('')})
     }
     for(const op of manual.ops){
       const b=project('b',manual.after,op.fromB,op.toB);
       if(!b||!analyses[k].right.some(r=>!r.id&&r.source==='manual'&&
           (b.start===b.end?r.from<=b.start&&b.start<=r.to:r.from<b.end&&r.to>b.start)))continue;
       mark('b',k,b.start,b.end,key);
       const a=project('a',manual.before,op.fromA,op.toA);
       if(a)mark('a',k,a.start,a.end,key)
     }
   }
   for(const p of document.querySelectorAll('.le-passage[data-has-notes]')){
     if(!targets.has(p))StudioLines.annotate(p,[])
   }
   for(const [p,ranges] of targets)StudioLines.annotate(p,ranges)
 }
 function rawPoint(p,node,offset){
   const m=p.querySelector('.le-mirror');
   if(!m.contains(node))return null;
   const r=document.createRange();
   r.selectNodeContents(m);r.setEnd(node,offset);
   return {side:sideOf(p),k:rowOf(p),offset:StudioLines.toRawOffset(p,r.toString().length)};
 }
 function domPoint(node,offset,range,first){
   const el=node.nodeType===3?node.parentElement:node;
   const p=el.closest?.('.le-passage');
   if(!p){
     // Triple-clicks and gestures that end in a gutter sometimes leave a
     // boundary on a paragraph or the pane instead of on a text node.
     const root=el.closest?.('#left,#right');
     if(!root||el.closest('.figure-slot,button'))return null;
     const passages=[...root.querySelectorAll('.row .le-passage')];
     if(!first)passages.reverse();
     const edge=passages.find(n=>range.intersectsNode(n.querySelector('.le-mirror')));
     return edge?{side:sideOf(edge),k:rowOf(edge),offset:first?0:StudioLines.value(edge).length}:null;
   }
   if(!sideOf(p))return null;
   if(node===p)return {side:sideOf(p),k:rowOf(p),offset:offset?StudioLines.value(p).length:0};
   return rawPoint(p,node,offset);
 }
 function selectionFrom(ch,a,b){
   if(!a||!b||a.side!==b.side)return null;
   if(a.k>b.k||(a.k===b.k&&a.offset>b.offset))[a,b]=[b,a];
   const range={side:a.side,k:a.k,start:a.offset,endK:b.k,end:b.offset};
   const quote=excerpt(ch,range);
   if(!quote||/[\uD800-\uDFFF]/u.test(quote))return null;
   // A filtered view must never add hidden text to the captured quotation.
   for(let i=a.k;i<=b.k;i++)if(!passage(a.side,i)||passage(a.side,i).closest('.figure-folded,.row[hidden]'))return null;
   return {...range,quote};
 }
 function fromDocument(ch){
   const t=document.activeElement;
   if(t?.matches('#right .le-input')&&t.selectionStart!==t.selectionEnd){
     const p=t.closest('.le-passage');
     const at=n=>({k:rowOf(p),side:'b',offset:StudioLines.toRawOffset(p,n)});
     return selectionFrom(ch,at(t.selectionStart),at(t.selectionEnd));
   }
   const selected=document.getSelection();
   if(!selected?.rangeCount||selected.isCollapsed)return null;
   const r=selected.getRangeAt(0);
   return selectionFrom(ch,domPoint(r.startContainer,r.startOffset,r,true),domPoint(r.endContainer,r.endOffset,r,false));
 }
 function mirrorRange(p,a,b){
   const m=p.querySelector('.le-mirror'),walker=document.createTreeWalker(m,NodeFilter.SHOW_TEXT);
   const range=document.createRange();
   function point(n){
     let node=walker.currentNode,rest=n;
     if(node===m)node=walker.nextNode();
     while(node){
       if(rest<=node.length)return [node,rest];
       rest-=node.length;node=walker.nextNode();
     }
     return [m,m.childNodes.length];
   }
   range.setStart(...point(StudioLines.toViewOffset(p,a)));
   walker.currentNode=m;
   range.setEnd(...point(StudioLines.toViewOffset(p,b)));
   return range;
 }
 function boxes(p,a,b){
   const range=mirrorRange(p,a,b);
   const rects=Array.from(range.getClientRects?.()||[]).filter(r=>r.height>0);
   if(rects.length)return rects;
   return [range.getBoundingClientRect?.()||p.getBoundingClientRect()];
 }
 function extent(p,pos){
   const i=rowOf(p);
   return boxes(p,i===pos.k?pos.start:0,i===pos.endK?pos.end:StudioLines.value(p).length);
 }
 // Paint empty, pointer-transparent boxes outside both text representations.
 // A jump never selects a textarea, edits its contents or changes a copy.
 function paint(pos){
   const marks=[];
   for(let i=pos.k;i<=pos.endK;i++){
     const p=passage(pos.side,i);
     if(!p)continue;
     const base=(p.closest('.join-reading')||p).getBoundingClientRect(),seen=new Set();
     for(const r of extent(p,pos)){
       const key=[r.top,r.left,r.width,r.height].join(',');
       if(seen.has(key))continue;
       seen.add(key);
       const mark=element('i','sc-mark');
       mark.setAttribute('aria-hidden','true');
       Object.assign(mark.style,{top:(r.top-base.top)+'px',left:(r.left-base.left)+'px',
           width:Math.max(3,r.width||0)+'px',height:(r.height||base.height)+'px'});
       p.append(mark);marks.push(mark);
     }
   }
   return marks;
 }
 // An editable paragraph has its own native textarea. When dragging beyond
 // that control, hit-test its mirror to continue the selection in other rows.
 function underPointer(p,x,y){
   p.classList.add('sc-measure');
   try{
     const m=p.querySelector('.le-mirror'),r=m.getBoundingClientRect();
     x=Math.max(r.left+1,Math.min(x,r.right-1));
     y=Math.max(r.top+1,Math.min(y,r.bottom-1));
     const point=document.caretPositionFromPoint?.(x,y);
     if(point)return rawPoint(p,point.offsetNode,point.offset);
     const range=document.caretRangeFromPoint?.(x,y);
     if(range)return rawPoint(p,range.startContainer,range.startOffset);
   }finally{p.classList.remove('sc-measure')}
   return null;
 }
 const location=pos=>{
   const name=i=>i?'第 '+i+' 段':'章标题';
   return (pos.side==='a'?'原稿':'修改稿')+' · '+name(pos.k)+(pos.endK===pos.k?'':' 至 '+name(pos.endK));
 };
 function quoted(pos){
   if(pos.quote.trim())return pos.quote;
   return /[\n\r\u2028\u2029]/.test(pos.quote)?'选中的换行':'选中的空格';
 }
 function card(ch,note,jump){
   const item=element('article','md-change sc-card');
   const meta=StudioDetails.byline(note.actor?.name,note.at);
   item.setAttribute('role','group');
   const source=element('span','sc-source',location(note));
   const quote=element('span','sc-quote',quoted(note));quote.dir='auto';
   const comment=element('p','sc-text',note.text);comment.dir='auto';
   const warn=element('p','sc-stale','原句已变动或位置不明确，保留原引用。');
   function sync(){
     const pos=resolve(ch,note);
     source.textContent=location(note)+(pos?.originalReference?' · 原文对照':'');
     warn.hidden=!!pos;
     item.tabIndex=pos?0:-1;
     item.classList.toggle('sc-unlinked',!pos);
     return pos;
   }
   function activate(e){
     if(e.defaultPrevented||e.isComposing||e.metaKey||e.ctrlKey||e.altKey||e.shiftKey||
        e.target.closest?.('a,button,input,textarea,select,summary,[contenteditable]'))return;
     const selection=document.getSelection();
     if(selection?.rangeCount&&!selection.isCollapsed&&selection.getRangeAt(0).intersectsNode(item))return;
     const pos=sync();
     if(pos)jump(pos,item);
   }
   item.onclick=activate;
   item.onkeydown=e=>{
     if(e.target!==item||e.repeat||!['Enter',' '].includes(e.key))return;
     activate(e);
     e.preventDefault();
   };
   item.append(meta,source,quote,comment,warn);
   return {card:item,sync};
 }
 function mount({chapter,events,submit,onCards,showPanel,showSide,dock}){
   const trigger=element('button','sc-trigger');
   trigger.type='button';trigger.hidden=true;
   trigger.title='添加评论';
   trigger.innerHTML='<svg viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linejoin="round" stroke-linecap="round" aria-hidden="true"><path d="M3 5a2 2 0 0 1 2-2h10a2 2 0 0 1 2 2v8a2 2 0 0 1-2 2H9l-4.5 3v-3A2 2 0 0 1 3 13Z"/><path d="M7 7h6m-6 4h4"/></svg>评论';
   const editor=element('div','sc-editor');
   editor.hidden=true;editor.setAttribute('role','dialog');editor.setAttribute('aria-label','添加评论');
   const title=element('div','sc-heading'),preview=element('div','sc-quote');
   const field=element('textarea','sc-input');
   field.placeholder='添加评论…';field.rows=3;field.setAttribute('aria-label','评论内容');
   const buttons=element('div','sc-buttons');
   const error=element('p','sc-error');error.setAttribute('role','alert');
   const cancel=element('button','sc-cancel','取消'),send=element('button','sc-send','提交');
   cancel.type=send.type='button';
   buttons.append(cancel,send);
   editor.append(title,preview,field,error,buttons);
   document.body.append(trigger);
   const listeners=new AbortController();
   if(dock)dock.mount(editor,listeners.signal);
   else document.body.append(editor);
   const listen=(node,type,fn,capture=false)=>node.addEventListener(type,fn,{signal:listeners.signal,capture});
   let current,selected,anchor,drag,custom,frame,marks=[],pending=false,timeout,focusCard;
   let figure=null,markedImage=null;
   let cards=new Map();
   let composing=false,disposed=false;
   function clearMarks(){
     clearTimeout(timeout);
     for(const m of marks)m.remove();
     marks=[];
     focusCard?.removeAttribute('aria-current');focusCard=null;
   }
   function markImage(image){
     if(markedImage!==image)markedImage?.setAttribute('aria-pressed','false');
     markedImage=image;
     image?.setAttribute('aria-pressed','true');
   }
   function hide(){
     if(figure){markImage(null);figure=null}
     trigger.hidden=true;selected=null;custom=false;
   }
   function clear(){
     cancelAnimationFrame(frame);
     clearMarks();hide();drag=null;
     if(document.activeElement===field)field.blur();
     editor.hidden=true;field.value='';error.textContent='';
   }
   function place(box,r){
     const view=window.visualViewport;
     const x=view?.offsetLeft||0,y=view?.offsetTop||0;
     const w=view?.width||innerWidth,h=view?.height||innerHeight;
     const left=r.left+(r.width||0)/2-box.offsetWidth/2;
     const below=r.bottom+9,above=r.top-9-box.offsetHeight;
     const top=above>y+8?above:below;
     box.style.left=Math.max(x+8,Math.min(x+w-box.offsetWidth-8,left))+'px';
     box.style.top=Math.max(y+8,Math.min(y+h-box.offsetHeight-8,top))+'px';
   }
   function finish(pos,isDrag=false){
     if(!editor.hidden)return;
     if(!pos)return hide();
     const end=passage(pos.side,pos.endK);
     if(!end)return hide();
     const rects=extent(end,pos);
     anchor=rects.at(-1);
     const bounds=pane(pos.side).getBoundingClientRect();
     if(bounds.height&&(anchor.bottom<=bounds.top||anchor.top>=bounds.bottom)){
       const start=passage(pos.side,pos.k);
       if(!start)return hide();
       anchor=extent(start,pos)[0];
       if(anchor.bottom<=bounds.top||anchor.top>=bounds.bottom)return hide();
     }
     selected=pos;custom=isDrag;trigger.hidden=false;place(trigger,anchor);
   }
   function schedule(){
     if(disposed||figure||!editor.hidden||composing||drag||custom||!current)return;
     cancelAnimationFrame(frame);
     frame=requestAnimationFrame(()=>{
       if(!figure&&!drag&&!custom&&!disposed&&editor.hidden&&!composing&&document.activeElement!==trigger){
         finish(fromDocument(current));
       }
     });
   }
   function imageTarget(){
     const slot=[...pane('b').querySelectorAll('.figure-slot')].find(s=>s.dataset.figureId===figure.id);
     return slot?.querySelector('.book-figure');
   }
   function positionImage(){
     const image=imageTarget();
     markImage(image);
     if(!editor.hidden)return;
     if(!image)return hide();
     const bounds=pane('b').getBoundingClientRect(),rect=image.getBoundingClientRect();
     const top=Math.max(rect.top,bounds.top),bottom=Math.min(rect.bottom,bounds.bottom);
     if(bottom<=top||!rect.width)return hide();
     trigger.hidden=false;
     trigger.style.left=Math.max(rect.left,rect.right-trigger.offsetWidth-6)+'px';
     trigger.style.top=Math.max(top,Math.min(bottom-trigger.offsetHeight,top+6))+'px';
   }
   function pickFigure(fig,keyboard){
     if(!dock||!current)return;
     if(hasDraft()){dock.busy();focusDraft();return}
     clear();
     figure=fig;
     positionImage();
     if(keyboard&&!trigger.hidden)trigger.focus({preventScroll:true});
   }
   function validTarget(){
     if(figure)return current.figures?.some(f=>f.id===figure.id&&f.k===figure.k)&&
       !['inactive','rejected'].includes(StudioReview.figureStatus(current,figure.id));
     return selected&&excerpt(current,selected)===selected.quote;
   }
   function refreshTarget(reveal=false){
     if(!dock||editor.hidden)return;
     clearMarks();
     if(!validTarget())return;
     if(figure)markImage(imageTarget());
     else marks=paint(selected);
     const el=figure?markedImage:marks[0];
     if(!reveal||!el)return;
     const panel=pane(figure?'b':selected.side),bounds=panel.getBoundingClientRect();
     const rect=el.getBoundingClientRect();
     if(rect.top<bounds.top||rect.bottom>bounds.bottom){
       panel.scrollTop+=rect.top-bounds.top-Math.max(0,(bounds.height-rect.height)/2);
     }
   }
   function focusDraft(){
     if(editor.hidden)return;
     if(dock){
       dock.open(editor);
       refreshTarget(true);
     }else place(editor,anchor);
     field.focus({preventScroll:true});
   }
   function compose(){
     if(!current||!editor.hidden)return;
     if(!validTarget())return hide();
     clearMarks();
     if(!dock)marks=paint(selected);
     trigger.hidden=true;editor.hidden=false;
     title.textContent='添加评论 · '+(figure?'第 '+figure.k+' 段 · 插图':location(selected));
     preview.textContent=figure?'《'+figure.title+'》':quoted(selected);
     field.value='';send.disabled=true;
     focusDraft();
   }
   trigger.onmousedown=e=>e.preventDefault();
   trigger.onclick=compose;
   cancel.onclick=clear;
   field.oninput=()=>{error.textContent='';send.disabled=pending||!field.value.trim()};
   StudioDetails.commentKeys(field,()=>send.click());
   send.onclick=async()=>{
     const text=field.value.trim();
     if(!text||(!selected&&!figure)||pending||composing)return;
     if(current!==chapter()||!validTarget()){
       error.textContent=figure?'插图已变动，请保留评论后重新选择。':'所选文字已变动，请复制评论内容后重新选择。';return;
     }
     const target=current;
     const previous=(events()||[]).reduce((n,e)=>e?.kind==='selection'?Math.max(n,e.seq||0):n,0);
     pending=true;send.disabled=cancel.disabled=field.readOnly=true;
     try{
       const fig=figure;
       const payload=fig?{kind:'comment',posted:true,id:fig.id,k:fig.k,text}:{kind:'selection',...selected,text};
       if(!await submit(payload))throw Error();
       if(disposed||target!==chapter())return;
       clear();update();
       if(fig)dock.sent(fig);
       else showPanel?.(previous);
     }catch{
       if(target===chapter()){
         error.textContent='评论暂未提交，内容已保留。请检查状态后重试。';
         field.focus({preventScroll:true});
       }
     }finally{
       pending=false;send.disabled=cancel.disabled=field.readOnly=false;
     }
   };
   function jump(pos,item){
     if(!editor.hidden){focusDraft();return}
     hide();clearMarks();
     showSide?.(pos.side);
     dock?.revealQuote?.(pos);
     const p=passage(pos.side,pos.k);
     if(!p)return;
     const panel=pane(pos.side),bounds=panel.getBoundingClientRect();
     panel.scrollTop+=extent(p,pos)[0].top-bounds.top-panel.clientHeight*.3;
     marks=paint(pos);
     if(item.onscactivate)item.onscactivate();
     else{focusCard=item;item.setAttribute('aria-current','true')}
     timeout=setTimeout(clearMarks,4200);
   }
   function update(){
     if(disposed)return;
     const ch=chapter();
     if(ch!==current){clear();cards.clear();current=ch}
     if(figure)positionImage();
     if(dock&&!editor.hidden)refreshTarget();
     if(selected&&excerpt(ch,selected)!==selected.quote){
       clearMarks();
       if(editor.hidden)hide();
     }
     const next=new Map(),items=[];
     for(const [index,note] of (ch&&events()||[]).entries()){
       if(note?.kind!=='selection'||typeof note.quote!=='string'||typeof note.text!=='string'||
          (note.chapter&&note.chapter!==ch.id))continue;
       const key='selection:'+(note.seq??note.version??'legacy-'+index);
       if(next.has(key))continue;
       // The same immutable event can be returned in successive snapshots.
       // Keep the actual card, including keyboard focus, across tab changes.
       const entry=cards.get(key)||card(ch,note,jump);
       const pos=entry.sync();
       next.set(key,entry);
       items.push({key,pos,k:note.k,from:pos?.start??note.start,note,card:entry.card});
     }
     cards=next;
     if(ch)onCards?.(items);
   }
   listen(document,'keydown',e=>{
     if(e.isComposing||composing)return;
     if(figure&&editor.hidden&&e.target===trigger&&['Enter',' '].includes(e.key))return;
     if((e.ctrlKey||e.metaKey)&&e.altKey&&e.key.toLowerCase()==='m'&&editor.hidden&&current){
       if(!figure&&!custom)finish(fromDocument(current));
       if(figure||selected){e.preventDefault();compose()}
     }else if(e.key==='Escape'&&(!editor.hidden||!trigger.hidden)){
       if(dock&&!editor.hidden&&!editor.contains(e.target))return;
       e.preventDefault();e.stopPropagation();
       if(dock&&hasDraft()){field.blur();return}
       if(!pending)clear();
     }else if(editor.contains(e.target)){
       if(e.target===field&&e.key==='Enter')return;
       e.stopPropagation();
     }else if(editor.hidden&&custom&&!e.metaKey&&!e.ctrlKey)clear();
   },true);
   listen(document,'compositionstart',()=>{composing=true;if(editor.hidden)hide()},true);
   listen(document,'compositionend',()=>{composing=false},true);
   listen(document,'selectionchange',schedule);
   listen(document,'select',schedule,true);
   listen(document,'keyup',e=>{if(e.key!=='Escape'&&!editor.contains(e.target))schedule()});
   listen(document,'input',e=>{if(e.target.matches?.('.le-input')&&editor.hidden)clear()},true);
   listen(document,'pointerdown',e=>{
     if(dock&&e.target.closest?.('#refreshBook'))return;
     if(trigger.contains(e.target)||editor.contains(e.target))return;
     if(!editor.hidden){
       if(!field.value.trim()&&!pending)clear();
       else return;
     }
     clear();
     if(e.button!==0||e.pointerType==='touch'||!e.target.matches?.('#right .le-input'))return;
     const input=e.target,p=input.closest('.le-passage');
     drag={field:input,p,id:e.pointerId,x:e.clientX,y:e.clientY};
   },true);
   function dragRange(e){
     if(!drag||drag.id!==e.pointerId)return null;
     const {p,field}=drag;
     const target=document.elementFromPoint?.(e.clientX,e.clientY)||e.target;
     const other=target.closest?.('#right .le-passage');
     if(!other||p===other)return null;
     const from=drag.from??=underPointer(p,drag.x,drag.y)||{
       side:'b',k:rowOf(p),offset:StudioLines.toRawOffset(p,field.selectionDirection==='backward'?field.selectionEnd:field.selectionStart)
     };
     return selectionFrom(current,from,underPointer(other,e.clientX,e.clientY));
   }
   listen(document,'pointermove',e=>{
     if(!drag||drag.id!==e.pointerId)return;
     const pos=dragRange(e);
     if(!pos&&!drag.range)return;
     drag.range=pos;
     clearMarks();
     if(pos)marks=paint(pos);
   },true);
   listen(document,'pointerup',e=>{
     if(!editor.hidden||trigger.contains(e.target))return;
     if(drag){
       const pos=dragRange(e)||drag.range;
       const t=drag.field;drag=null;
       if(pos){
         t.setSelectionRange(t.selectionEnd,t.selectionEnd);
         clearMarks();marks=paint(pos);finish(pos,true);
         return;
       }
     }
     schedule();
   },true);
   listen(document,'pointercancel',()=>{if(drag){drag=null;clearMarks()}},true);
   listen(document,'scroll',e=>{
     if(figure&&editor.hidden&&e.target===pane('b'))positionImage();
     if(editor.hidden&&!drag&&(e.target===pane('a')||e.target===pane('b'))&&selected)finish(selected,custom);
   },true);
   function resize(){
     if(figure){positionImage();return}
     if(dock&&!editor.hidden){refreshTarget(true);return}
     if(!editor.hidden)place(editor,anchor);
     else if(selected)finish(selected,custom);
     clearMarks();
     if(selected&&(custom||!editor.hidden))marks=paint(selected);
   }
   listen(window,'resize',resize);
   if(window.visualViewport)listen(window.visualViewport,'resize',resize);
   update();
   function rememberSelection(next){
     if(pending||drag||composing)return null;
     const pos=selected||fromDocument(current);
     const fig=figure&&next.figures.find(f=>f.id===figure.id&&f.k===figure.k);
     if(figure&&(!fig||['inactive','rejected'].includes(StudioReview.figureStatus(next,fig.id))))return null;
     if(pos&&excerpt(next,pos)!==pos.quote)return null;
     const native=pos&&!custom&&editor.hidden&&!document.getSelection()?.isCollapsed;
     return ()=>{
       if(fig){figure=fig;positionImage()}
       if(!editor.hidden){refreshTarget();return}
       if(!pos)return;
       dock.revealQuote(pos);
       const a=passage(pos.side,pos.k),b=passage(pos.side,pos.endK);
       if(!a||!b)return;
       if(native){
         const range=mirrorRange(a,pos.start,pos.start),end=mirrorRange(b,pos.end,pos.end);
         range.setEnd(end.endContainer,end.endOffset);
         const s=document.getSelection();s.removeAllRanges();s.addRange(range);
       }
       if(custom){clearMarks();marks=paint(pos)}
       finish(pos,custom);
     }
   }
   function hasDraft(){return !disposed&&!editor.hidden&&(pending||!!field.value.trim())}
   return {update,hasDraft,rememberSelection,pickFigure,focusDraft,selecting:()=>composing||custom||!editor.hidden,dispose(){disposed=true;listeners.abort();clear();cards.clear();trigger.remove();editor.remove()}};
 }
 return Object.freeze({mount,context,resolve,annotate});
})();

;
// Read-only attribution for a shared review card. Event authors and times come
// from the server's ordered chapter log, never from the viewer or a draft.
globalThis.StudioHistory=(()=>{
  'use strict';
  const expanded=new Set();
  const clock=new Intl.DateTimeFormat('zh-CN',{
    timeZone:'Asia/Shanghai',year:'numeric',month:'2-digit',day:'2-digit',
    hour:'2-digit',minute:'2-digit',second:'2-digit',hourCycle:'h23'
  });
  let listSerial=0;

  function element(tag,cls,text){
    const node=document.createElement(tag);
    if(cls)node.className=cls;
    if(text!==undefined)node.textContent=text;
    return node;
  }
  function nameOf(event){
    const user=event?.actor;
    if(!user?.id||typeof user.name!=='string')return '未署名';
    const name=user.name.trim().replace(/[\p{Cc}\p{Cf}]/gu,'');
    // Codex is reserved for the seed proposals. Never attribute a participant's
    // edit, vote or comment to the generator, including in an imported log.
    if(!name||name.normalize('NFKC').replace(/\s/g,'').toLowerCase()==='codex')return '未署名';
    return name;
  }
  function scope({chapter,id,k,kind='content'}){
    const manualId='manual-'+chapter+'-'+k;
    const manual=!id||id===manualId;
    return {chapter,k,kind,manual,id:manual?manualId:id};
  }
  function records(target,events){
    const seen=new Set(), list=[];
    for(const event of events||[]){
      if(!event||event.k!==target.k||(event.chapter!=null&&event.chapter!==target.chapter))continue;
      if(event.kind==='edit'){
        if(target.kind!=='content'||(event.id?event.id!==target.id:!target.manual))continue;
      }else if(event.kind==='review'){
        if(target.manual||event.id!==target.id||(typeof event.accept!=='boolean'&&!(event.action==='discuss'&&event.round===1))||
           (event.round!==1&&event.round!==2))continue;
      }else continue;
      // Network retries may repeat a row.
      if(Number.isSafeInteger(event.seq)){
        if(seen.has(event.seq))continue;
        seen.add(event.seq);
      }
      list.push(event);
    }
    return list.sort((a,b)=>(a.seq??a.version??0)-(b.seq??b.version??0));
  }
  // Posted messages are independent events. Only the earlier autosaving
  // composer replaced the same person's draft (including clearing it).
  function editorTarget(event,bySeq){
    const {actor,replyTo:ref,inReplyToSeq:seq}=event;
    if(actor?.id!=='assistant:codex'||actor.type!=='assistant'||actor.name!=='Codex'||
       event.round!==0||event.posted!==true||!ref||!Number.isSafeInteger(ref.seq))return;
    const root=bySeq.get(ref.seq);
    if(!root||root.replyTo||root.kind!==ref.kind||root.seq>=event.seq||
       root.k!==event.k||root.editSeq!==event.editSeq||!root.text?.trim()||
       !(root.kind==='selection'?event.id==='selection-'+root.seq:
        root.kind==='comment'&&root.posted===true&&event.id===root.id))return;
    if(seq===undefined)return root;
    const target=bySeq.get(seq);
    if(Number.isSafeInteger(seq)&&root.seq<seq&&seq<event.seq&&target?.kind==='comment'&&
       target.posted===true&&target.id===event.id&&target.k===event.k&&target.editSeq===event.editSeq&&
       target.replyTo?.seq===root.seq&&target.replyTo.kind===root.kind&&
       target.actor?.id!=='assistant:codex'&&target.text?.trim())return target;
  }
  function comments({chapter,events}){
    const seen=new Set(),drafts=new Map(),posted=[];
    const order=(a,b)=>(a.seq??a.version??0)-(b.seq??b.version??0);
    const rows=(events||[]).filter(e=>e?.kind==='comment'&&typeof e.text==='string'&&
      (e.chapter==null||e.chapter===chapter)).sort(order);
    const bySeq=new Map((events||[]).filter(e=>e.chapter==null||e.chapter===chapter).map(e=>[e.seq,e]));
    for(const event of rows){
      const seq=event.seq??event.version;
      if(seq!=null){
        if(seen.has(seq))continue;
        seen.add(seq);
      }
      const actor={id:event.actor?.id,name:nameOf(event)};
      const note={...event,actor,seq};
      delete note.editorTarget;
      const target=editorTarget(event,bySeq);
      if(target){
        actor.name='Codex';
        note.editorTarget={seq:target.seq,author:nameOf(target)};
      }
      if(event.posted===true){
        if(note.text.trim())posted.push(note);
        continue;
      }
      const key=JSON.stringify([event.id,event.k,event.actor?.id??event.round??null]);
      if(note.text.trim())drafts.set(key,note);
      else drafts.delete(key);
    }
    return [...drafts.values(),...posted].sort(order);
  }
  function author(props){
    const target=scope(props);
    if(!target.manual)return 'Codex';
    const edits=records(target,props.events).filter(e=>e.kind==='edit');
    return nameOf(edits.at(-1));
  }
  function timestamp(value){
    const date=typeof value==='string'?new Date(value):null;
    if(!date||!Number.isFinite(date.getTime()))return element('span','sh-time','时间未记录');
    const fields=Object.fromEntries(clock.formatToParts(date).map(p=>[p.type,p.value]));
    const day=fields.month+'-'+fields.day, time=fields.hour+':'+fields.minute;
    const label=fields.year+'-'+day+' '+time+':'+fields.second+' 北京时间';
    const node=element('time','sh-time',day+' '+time);
    node.dateTime=date.toISOString();
    node.title=label;
    node.setAttribute('aria-label',label);
    return node;
  }
  function eventRow(event){
    const {kind,round,accept}=event;
    const stage=round===1?'一审':round===2?'二审':'';
    const action=kind==='edit'?'修改了本段':stage+(event.action==='discuss'?'待讨论':accept?'同意':'不同意');
    const entry=element('li','sh-entry sh-'+kind);
    if(kind==='review')entry.classList.add(event.action==='discuss'?'sh-discuss':accept?'sh-yes':'sh-no');
    const line=element('div','sh-byline');
    line.append(element('bdi','sh-name',nameOf(event)),element('span','sh-action',action),timestamp(event.at));
    entry.append(line);
    return entry;
  }
  function render(props){
    const target=scope(props), entries=records(target,props.events);
    const root=element('section','sh-history');
    root.setAttribute('aria-label',target.manual?'本段修改记录':'建议与审阅记录');
    const top=element('div','sh-top');
    root.append(top);
    // The card header already identifies the author of the suggestion.
    if(!entries.length)return root;

    // Keep each reviewer's decision in view. When a conversation grows,
    // collapse only earlier entries from the same person and action.
    const latest=new Map();
    for(const event of entries){
      const group=[event.kind,event.round??0,event.actor?.id??null];
      latest.set(JSON.stringify(group),event);
    }
    const recent=new Set(latest.values());
    const list=element('ol','sh-log');
    list.id='sh-log-'+(++listSerial);
    root.append(list);
    const fold=entries.length>4&&entries.length>recent.size;
    const key=JSON.stringify([target.chapter,target.id]);
    const earlier=[];
    for(const event of entries){
      const row=eventRow(event);
      list.append(row);
      if(fold&&!recent.has(event))earlier.push(row);
    }
    if(fold){
      const toggle=element('button','sh-toggle');
      toggle.type='button';
      toggle.setAttribute('aria-controls',list.id);
      top.append(toggle);
      function show(open){
        toggle.setAttribute('aria-expanded',String(open));
        toggle.textContent=open?'收起记录':'全部 '+entries.length+' 条记录';
        for(const row of earlier)row.hidden=!open;
      }
      toggle.onclick=()=>{
        if(expanded.has(key))expanded.delete(key);
        else expanded.add(key);
        show(expanded.has(key));
      };
      show(expanded.has(key));
    }
    return root;
  }
  return Object.freeze({render,author,comments});
})();

;
// Member identity is assigned by the authenticated server. Only immutable
// published notes appear in the review filters, never another person's draft.
const typing=new WeakMap();
// Keep the paragraph and its receipt observer. Only editorial sources reach
// this renderer; ordinary comments, quotations and manual edits stay literal.
function formatExplanation(p,text,chapter,source){
  if(typeof text!=='string'||!text.trim())return;
  const first=/^\s*改了什么(?:[ \t]*[：:]|(?=\s))/.exec(text);
  const rest=first&&text.slice(first[0].length);
  // Prefer a heading on its own line over the same words inside a quotation.
  const second=rest&&(/^[ \t]*为什么(?:[ \t]*[：:]|(?=\s))/m.exec(rest)||
    /(?<![“「『"‘])为什么[ \t]*[：:]/.exec(rest));
  let change,why;
  if(second){
    change=rest.slice(0,second.index);
    why=rest.slice(second.index+second[0].length);
  }else if(source){
    const reply=!chapter.figures.includes(source);
    if(reply?!source.editorTarget:['inactive','rejected'].includes(StudioReview.figureStatus(chapter,source.id)))return;
    const map=chapter.displayLabels?.[reply?'replies':'figures'];
    const key=reply?source.seq:source.id;
    if(!map||typeof map!=='object'||Array.isArray(map)||!Object.hasOwn(map,key))return;
    const entry=map[key];
    if(entry?.original!==text)return;
    ({change,why}=entry);
  }
  if(![change,why].every(s=>typeof s==='string'&&s.trim()))return;
  p.classList.add('md-explanation');
  p.replaceChildren();
  for(const [title,body] of [[second?first[0]:'改了什么',change],[second?second[0]:'为什么',why]]){
    const heading=document.createElement('strong'),content=document.createElement('span');
    heading.textContent=title.trim();
    content.textContent=body.trim();
    // Preserve literal whitespace for textContent without extra blank lines.
    p.append(title.match(/^\s*/)[0],heading,body.match(/^\s*/)[0],content,body.match(/\s*$/)[0]);
  }
}
const collaborationCards={
  formatExplanation,
  trackInput(c,k,before){
    const row=c.rows[k];
    if(typing.get(row)?.events!==remote.events)typing.set(row,{events:remote.events,before});
  },
  events:()=>remote.events,
  sharedColors(c,k){
    const preview=typing.get(c.rows[k]);
    return {events:remote.events,user:remote.user,role:remote.role,
      preview:preview?.events===remote.events&&remote.dirty()?preview.before:null};
  },
  activeRole:()=>remote.role,
  viewRound:()=>directory.round(),
  onOtherRound(figureRound){
    const next=directory.round()===1?2:1,label=next===1?'一轮':'二轮';
    if(figureRound!==next)return toast('请切换到'+label+'审核查看这条内容。');
    // Only the directory view changes. The session still owns all permissions.
    const select=$('reviewRound');
    select.value=String(next);
    select.dispatchEvent(new Event('change',{bubbles:true}));
    toast('已切换到'+label+'审核查看这张插图，审核权限不变。');
  },
  reviewGroups,
  onComment:payload=>remote.post(payload),
  listComments:chapter=>StudioHistory.comments({chapter:chapter.id,events:remote.events}),
  reviewHistory:(chapter,item)=>StudioHistory.render({
    chapter:chapter.id,k:item.k,id:item.id,kind:item.tab,events:remote.events,actor:remote.user
  })
};

// Only anonymous, per-event read receipts leave memory. No account, session,
// manuscript text or drafts are stored in the browser.
const receiptMemory=new Set();
async function receiptKey(user,chapter,event){
  const identity=JSON.stringify([location.pathname,user,chapter,event.kind,event.seq,event.at]);
  const hash=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(identity));
  return 'studio-read-'+Array.from(new Uint8Array(hash),n=>n.toString(16).padStart(2,'0')).join('');
}
function receipt(key,save=false){
  if(!/^studio-read-[a-f0-9]{64}$/.test(key))return false;
  if(save)receiptMemory.add(key);
  try{
    if(save)localStorage.setItem(key,'1');
    return receiptMemory.has(key)||localStorage.getItem(key)==='1';
  }catch{return receiptMemory.has(key)}
}
// A trusted editor response belongs to the thread, not either reviewer.
// Filter individual events, never a whole thread or an author's display name.
const editorialReply=e=>e?.kind==='comment'&&e.actor?.id==='assistant:codex';
function discussionRound(note,events,root){
  function recorded(e){
    if(e?.round===1||e?.round===2)return e.round;
    return e?.actor?.role==='first'?1:e?.actor?.role==='second'?2:0;
  }
  if(recorded(note))return recorded(note);
  if(root&&recorded(root))return recorded(root);
  // Selections used to omit round. Only use unambiguous historical evidence.
  const roles=new Set(events.filter(e=>e.actor?.id===note.actor?.id&&
    (e.kind==='review'||e.kind==='comment')).map(recorded).filter(Boolean));
  return roles.size===1?[...roles][0]:0;
}
// A viewing round never changes remote.role. Group roots, not individual
// messages. Reading a reply only clears its ring, never moves the card.
function reviewGroups(chapter,items,comments,decisions){
 const round=directory.round(),work=directory.work(chapter);
 const groups=new Map(),threads=new Set(),events=remote.events;
 const roots=new Map();
 for(const item of comments){
  const root=item.parent||item;
  if(item.note.seq)roots.set(item.note.seq,item);
  if((discussionRound(item.note,events)||1)===round)threads.add(root);
 }
 for(const e of events){
  if(editorialReply(e))continue;
  const root=roots.get(e.replyTo?.seq);
  if(root&&(discussionRound(e,events,root.note)||1)===round)threads.add(root.parent||root);
 }
 for(const item of items){
  if(item.rejected)continue;
  const {id,manual}=item;
  const decision=decisions.get(id);
  if(decision?.status==='rejected')continue;
  const stage=item.round;
  if(round===1&&(stage===2||decision?.status==='accepted')){
   groups.set(item,'passed');
  }else if(round===2&&decision?.status==='accepted'){
   groups.set(item,'passed');
  }else if(stage===round&&work?.feedback.has(id)){
   groups.set(item,'feedback');
  }else if(stage===round||threads.has(item)||
           (manual&&(manual.stage==='second'?2:1)===round)){
   groups.set(item,'all');
  }
 }
 return groups;
}
// Review tasks persist independently of message read receipts. Use the
// directory snapshot even when the panel is filtered to a single card.
function paintReviewWork(chapter,tab,toggle){
  const work=directory?.work(chapter);
  function mark(target,round){
    target.querySelector(':scope > .review-dot')?.remove();
    if(!round)return;
    const dot=document.createElement('span');
    dot.className='review-dot';
    dot.dataset.round=String(round);
    dot.title=round===1?'一轮待审核':'二轮待审核';
    dot.setAttribute('role','img');dot.setAttribute('aria-label',dot.title);
    target.append(dot);
  }
  const selected=directory.round();
  const round=work?.counts[selected-1]?selected:0;
  mark(tab,round);mark(toggle,round);
  for(const slot of document.querySelectorAll('#right .figure-slot')){
    const id=slot.dataset.figureId;
    const pending=work?.pending.get(id);
    if(pending===selected)slot.dataset.todoRound=String(selected);
    else delete slot.dataset.todoRound;
    const fig=chapter.figures?.find(f=>f.id===id);
    if(!fig)continue;
    if(work?.feedback.has(id)){
      slot.querySelector('.figure-status').textContent='插图 · 已反馈，需修改';
      slot.setAttribute('aria-label','审阅插图《'+fig.title+'》，已反馈，需修改');
    }else setFigureStatus(slot,fig);
    if(pending===selected)slot.dataset.stage=pending===1?'pending':'first';
    else delete slot.dataset.stage;
    const image=slot.querySelector(':scope > .book-figure');
    if(image)image.setAttribute('aria-label',slot.getAttribute('aria-label')+'，定位审阅卡并显示评论按钮');
  }
  for(const card of document.querySelectorAll('#detailPanel .md-change[data-id]')){
    const id=card.dataset.id,badge=card.querySelector(':scope > .md-bar > .md-origin');
    const header=card.querySelector(':scope > .md-byline');
    if(header)mark(header,work?.pending.get(id)===selected?selected:0);
    if(!badge)continue;
    if(id.startsWith('manual-')&&badge.textContent==='手改 · 待审')badge.textContent='手改';
    if((work?.feedback.has(id)||work?.linked.has(id))&&Number(card.dataset.round)===selected){
      badge.dataset.original??=badge.textContent;
      badge.textContent=work.linked.has(id)?'随图待审':'已反馈，需修改';
    }else if(badge.dataset.original!=null){
      badge.textContent=badge.dataset.original;
      delete badge.dataset.original;
    }
  }
}
let stopUnread=()=>{};
collaborationCards.updateUnread=(chapter,items,tab,toggle,groupsByCard)=>{
  paintReviewWork(chapter,tab,toggle);
  stopUnread();
  const viewer=remote.user.id,events=remote.events,selected=directory.round();
  const entries=[],targets=new Set([tab,toggle]);
  let stopped=false;
  function register(node,event,card,root){
    if(!node||editorialReply(event)||!event?.actor?.id||event.actor.id===viewer||!Number.isSafeInteger(event.seq))return;
    const choice=groupsByCard.get(card);
    if(!choice||(discussionRound(event,events,root)||1)!==selected)return;
    targets.add(choice);
    const byline=node.querySelector(':scope > .md-byline');
    const header=card.querySelector(':scope > .md-byline');
    const text=node.querySelector(':scope > .md-note-text,:scope > .sc-text');
    if(!byline||!header||!text)return;
    targets.add(byline);targets.add(header);
    entries.push({event,text,byline,header,choice,round:selected});
  }
  const bySeq=new Map(events.map(e=>[e.seq,e]));
  for(const item of items){
    const main=item.parent?.card||item.card;
    if(item.note.kind==='selection'||item.note.posted===true)register(item.card,item.note,main);
    for(const row of item.card.querySelectorAll('.md-response'))register(row,bySeq.get(+row.dataset.seq),main,item.note);
  }
  function paint(){
    const groups=new Map();
    for(const e of entries)if(e.unread){
      for(const target of [tab,toggle,e.choice,e.byline,e.header]){
        if(!groups.has(target))groups.set(target,new Set());
        groups.get(target).add(e.round);
      }
    }
    for(const target of targets){
      target.querySelector(':scope > .unread-dots')?.remove();
      if(!groups.has(target))continue;
      const dots=document.createElement('span');dots.className='unread-dots';
      for(const round of [1,2,0])if(groups.get(target).has(round)){
        const dot=document.createElement('span');
        dot.className='unread-dot';dot.dataset.round=String(round);
        dot.title=(['','一轮','二轮'][round])+'未读评论';
        dot.setAttribute('role','img');dot.setAttribute('aria-label',dot.title);
        dots.append(dot);
      }
      target.append(dots);
    }
  }
  // Require continuous visibility of the message itself, even for long cards.
  function visible(text){
    if(document.hidden||!text.isConnected||!text.getClientRects().length)return false;
    const r=text.getBoundingClientRect(),area=text.closest('.md-scroll')?.getBoundingClientRect();
    if(!area||Math.min(r.bottom,area.bottom)-Math.max(r.top,area.top)<Math.min(.9*r.height,area.height*.7))return false;
    return text.contains(document.elementFromPoint(r.left+r.width/2,(Math.max(r.top,area.top)+Math.min(r.bottom,area.bottom))/2));
  }
  let timer;
  const onScreen=new Set();
  const observer=new IntersectionObserver(records=>{
    for(const row of records){
      if(row.isIntersecting)onScreen.add(row.target);
      else{
        onScreen.delete(row.target);
        const entry=entries.find(e=>e.text===row.target);
        if(entry)entry.start=null;
      }
    }
    check();
  });
  function check(){
    if(stopped)return;
    clearTimeout(timer);
    if(document.hidden||!onScreen.size)return;
    let pending=false,changed=false;
    for(const e of entries)if(e.unread&&onScreen.has(e.text)){
      pending=true;
      if(!visible(e.text)){e.start=null;continue}
      e.start??=performance.now();
      if(performance.now()-e.start<800)continue;
      receipt(e.key,true);e.unread=false;changed=true;observer.unobserve(e.text);onScreen.delete(e.text);
    }
    if(changed)paint();
    if(pending)timer=setTimeout(check,160);
  }
  const reset=()=>{for(const e of entries)e.start=null;check()};
  document.addEventListener('visibilitychange',reset);
  stopUnread=()=>{
    stopped=true;observer.disconnect();clearTimeout(timer);document.removeEventListener('visibilitychange',reset);
    for(const target of targets)target.querySelector(':scope > .unread-dots')?.remove();
  };
  Promise.all(entries.map(async e=>{
    e.key=await receiptKey(viewer,chapter.id,e.event);
    e.unread=!receipt(e.key);
  })).then(()=>{
    if(stopped)return;
    paint();
    for(const e of entries)if(e.unread)observer.observe(e.text);
  });
};


// Shared reader only. The editor is outside the reconciled card list and
// survives tab changes without becoming a review item or a second draft.
const reviewComposer={
  revealQuote(pos){StaticArt.revealQuote(pos)},
  mount(editor,signal){
    // The embedded reader shares the host's on-screen keyboard.
    const viewport=window.parent.visualViewport;
    const fit=()=>{
      const height=viewport?.scale===1?Math.min(innerHeight,viewport.height):innerHeight;
      $('workspace').style.setProperty('--comment-space',height+'px');
      if(document.activeElement===editor.querySelector('textarea')){
        const area=editor.parentElement;
        const delta=document.activeElement.getBoundingClientRect().bottom-area.getBoundingClientRect().bottom;
        if(delta>0)area.scrollTop+=delta+4;
      }
    };
    viewport?.addEventListener('resize',fit,{signal});
    window.addEventListener('resize',fit,{signal});
    fit();
    document.querySelector('#detailPanel .md-scroll').prepend(editor);
    editor.setAttribute('role','group');
  },
  open(editor){
    detailPanel.setOpen(true);
    detailPanel.setTab('all');
    editor.parentElement.scrollTop=0;
  },
  sent(fig){detailPanel.selectFigure(fig.k,fig.id)},
  busy(){toast('请先提交或取消正在写的新评论。')}
};
async function submitAnnotation(payload){
  const queued=payload.kind==='comment'?remote.post(payload):remote.selection(payload);
  if(!queued)return false;
  // The queue owns the input once accepted, including its idempotency key
  // and conflict recovery. Do not enqueue a second copy after a failed flush.
  if(!await remote.flush())toast('评论已保留在待同步输入中，请检查同步状态。');
  return true;
}

;
/* Inline review uses the same sentence comparisons as the two reading panes. */
globalThis.StudioDetails = (() => {
  'use strict';
  const name = k => k === 0 ? '章标题' : '第 '+k+' 段';
  const newline=/\r\n|[\r\n\u2028\u2029]/g;
  function node(tag, cls, text) {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  }
  function button(cls, text, title, action) {
    const e = node('button',cls,text);
    e.type = 'button';
    e.dataset.slot=cls==='md-tab'?'tabs-trigger':cls==='md-round'?'toggle-group-item':'button';
    e.title = title;
    e.setAttribute('aria-label',title);
    e.onclick = action;
    return e;
  }
  // Summarise the edit without restating either pane.
  function brief(ops,who) {
    const collect=side=>ops.map(op=>op[side]).join('');
    const a=collect('before'),b=collect('after');
    const lines=text=>(text.match(newline)||[]).length;
    const added=lines(b),removed=lines(a);
    const x=a.replace(newline,''),y=b.replace(newline,'');
    const words=text=>text.replace(/[\p{P}\s]/gu,'');
    const actions=[];
    if(words(x)!==words(y)) {
      actions.push(!words(x)?'补充了文字':!words(y)?'删减了文字':'调整了措辞');
    } else if(x!==y) {
      actions.push(x.replace(/\s/g,'')===y.replace(/\s/g,'')?'调整了空格':'调整了标点');
    }
    if(added&&removed) actions.push('调整了分行位置');
    else if(added) actions.push('把这里分成了 '+(added+1)+' 行');
    else if(removed) actions.push('合并了原来的分行');
    return who+(actions.join('，并')||'调整了这段文字')+'。';
  }
  function proposalNote(c,item) {
    const original=c.suggestions?.find(p=>p.id===item.id);
    return original?.note || brief([item],'我');
  }
  // Match assistant edits by ID and manual edits by their painted range.
  // One proposal may span several sentences in the same paragraph.
  function describe(k,analysis) {
    const groups=[],proposals=new Map();
    for(const d of analysis?.details||[]) {
      let last;
      for(const op of d.ops) {
        const {id,fromA,fromB}=op;
        let item=id?proposals.get(id):last&&!last.id?last:null;
        if(!item) {
          item={k,id,pending:op.source==='assistant',ops:[],fromA,fromB};
          groups.push(item);
          if(id)proposals.set(id,item);
        }
        item.ops.push(op);
        last=item;
      }
    }
    return groups;
  }
  const when=value=>{
    if(!value)return '';
    const d=new Date(value);
    return Number.isNaN(+d)?'':d.toLocaleString('zh-CN',{month:'numeric',day:'numeric',hour:'2-digit',minute:'2-digit',hour12:false});
  };
  function byline(author,at,ai=false){
    const line=node('div','md-byline');
    const label=author?.trim()||'未署名';
    const avatar=node('span','md-avatar',Array.from(label)[0].toUpperCase());
    if(ai)avatar.classList.add('md-codex');
    avatar.setAttribute('aria-hidden','true');
    line.append(avatar,node('bdi','',label));
    if(at){
      const stamp=node('time','',when(at));
      const date=new Date(at);
      if(Number.isFinite(+date)){
        stamp.dateTime=date.toISOString();
        stamp.title=date.toLocaleString('zh-CN',{timeZone:'Asia/Shanghai'})+' 北京时间';
      }
      line.append(stamp);
    }
    return line;
  }
  // Bind only to comment textareas. Some IMEs finish composition just
  // before reporting the same Enter as an ordinary keydown.
  function commentKeys(field,submit){
    let composing=false,guardUntil=0,newline=false;
    field.title='Enter 提交，Shift + Enter 换行';
    field.addEventListener('compositionstart',()=>{composing=true;newline=false});
    field.addEventListener('compositionend',()=>{
      composing=false;
      guardUntil=performance.now()+100;
    });
    field.addEventListener('keydown',event=>{
      newline=false;
      if(event.isComposing||composing||event.keyCode===229){guardUntil=performance.now()+100;return}
      if(event.key!=='Enter')return;
      event.stopPropagation();
      if(event.defaultPrevented)return;
      if(event.shiftKey){newline=true;return}
      event.preventDefault();
      if(!event.repeat&&performance.now()>=guardUntil&&field.value.trim())submit();
    });
    field.addEventListener('keyup',event=>{
      if(event.key==='Enter'){newline=false;guardUntil=0}
    });
    // Some soft keyboards emit only beforeinput for a line break.
    field.addEventListener('beforeinput',event=>{
      if(!['insertLineBreak','insertParagraph'].includes(event.inputType)||event.defaultPrevented||
         !event.cancelable||event.isComposing||composing||newline)return;
      event.preventDefault();
      if(performance.now()>=guardUntil&&field.value.trim())submit();
    });
  }
  function mount({host,toggle,locate,locateFigure,onResize,onDecide,onDecideFigure,onComment,onSubmit,onUpdate,
                  events=c=>c.edits||[],listComments,reviewHistory,activeRole,sharedColors,trackInput,updateUnread,viewRound,reviewGroups,onOtherRound,formatExplanation}) {
    const colorContext=(c,k)=>sharedColors?sharedColors(c,k):{events:events(c)};
    const journal=new Map(),inputKeys=new WeakMap();
    let draftStore;
    const author=note=>note.actor?.name||(activeRole?'未署名':'本机');
    let chapter,analyses,round=1,tab='all',mobileOpen=false,narrow,building=false;
    function explanation(cls,text,source){
      const p=node('p',cls,text);
      formatExplanation?.(p,text,chapter,source);
      return p;
    }
    let proposals,pending,decisions,edits=[],selections=[],comments=[],current=[],active;
    const reviewers=['','一审','二审'];
    const title=node('div','md-top'),caption=node('small','md-caption');
    const close=button('md-close icon','×','收起审阅',()=>{setOpen(false);toggle.focus({preventScroll:true})});
    const roles=node('div','md-rounds');
    roles.dataset.slot=activeRole?'badge':'toggle-group';
    roles.setAttribute('role','group');roles.setAttribute('aria-label','当前审阅人');
    if(!activeRole)for(const r of [1,2]){
      const choice=button('md-round',reviewers[r],reviewers[r],()=>switchTo(r));
      choice.dataset.round=String(r);roles.append(choice);
    }
    const heading=node('h2','','审阅');
    title.append(heading,caption,roles,close);
    const tabs=node('div','md-tabs'),issues=node('details','md-conflicts');
    tabs.dataset.slot='tabs-list';tabs.setAttribute('role','tablist');tabs.setAttribute('aria-label','审阅类型');
    // A card has exactly one DOM node. Moving it between filters preserves
    // comment drafts, expanded details and the identity of each posted note.
    const scroll=node('div','md-scroll'),cards=node('div','md-list'),empty=node('p','md-empty');
    scroll.setAttribute('role','tabpanel');scroll.append(issues,cards,empty);
    const views={},labels=activeRole?{all:'新评论与待审',feedback:'需修改',passed:'进入二轮'}:{all:'全部',content:'内容修改',figures:'插图',comments:'评论'};
    const keys=Object.keys(labels);
    for(const [i,key] of keys.entries()){
      const choice=button('md-tab',labels[key],labels[key],()=>setTab(key));
      choice.id='md-tab-'+key;choice.dataset.tab=key;
      choice.setAttribute('role','tab');
      choice.onkeydown=e=>{
        const next={ArrowRight:(i+1)%keys.length,ArrowLeft:(i+keys.length-1)%keys.length,Home:0,End:keys.length-1}[e.key];
        if(next==null)return;
        e.preventDefault();setTab(keys[next]);views[tab].choice.focus({preventScroll:true});
      };
      tabs.append(choice);views[key]={choice,offset:0,selected:null};
    }
    const footer=node('div','md-feedback'),status=node('span','md-status','汇总全书意见，保存到本地');
    status.setAttribute('role','status');
    const submit=button('md-submit','提交修改意见','提交修改意见',submitFeedback);
    footer.append(status,submit);
    if(activeRole){
      tabs.classList.add('md-status-tabs');
      heading.title='取消正文定位筛选';
      heading.onclick=clearFilter;
    }
    host.replaceChildren(title,tabs,scroll,...(onSubmit?[footer]:[]));
    function layout() {
      const small=window.innerWidth<955, open=!small||mobileOpen;
      const resize=narrow!==small||host.hidden===open;
      narrow=small;
      host.hidden=!open;
      close.hidden=!small;
      document.body.classList.toggle('details-open',open);
      document.body.classList.toggle('details-narrow',small&&open);
      toggle.setAttribute('aria-expanded',String(open));
      if(resize)onResize?.();
    }
    function setOpen(open) {
      if(window.innerWidth<955)mobileOpen=open;
      layout();
    }
    toggle.onclick=()=>setOpen(host.hidden);
    window.addEventListener('resize',layout);

    function finishComment() {
      const field=document.activeElement;
      if(field?.classList.contains('md-comment')&&host.contains(field))field.blur();
    }
    // Store keys, never card nodes: local edits and remote refreshes rebuild cards.
    let related=null;
    function clearFilter(){
      if(!related)return;
      related=null;
      views[tab].selected=null;
      display();
      scroll.scrollTop=views[tab].offset;
    }
    host.addEventListener('click',event=>{
      if(event.defaultPrevented||event.detail>1||document.getSelection()?.isCollapsed===false)return;
      if([host,scroll,cards,empty,title,tabs,footer,roles].includes(event.target))clearFilter();
    });
    function setTab(key,keepFilter=false) {
      if(activeRole&&key==='comments')key='all';
      if(!Object.hasOwn(views,key))return;
      if(!keepFilter)clearFilter();
      if(!activeRole&&key!=='comments')waitingSelection=null;
      const changed=tab!==key;
      if(changed){finishComment();views[tab].offset=scroll.scrollTop}
      tab=key;
      scroll.id='md-'+tab;
      scroll.setAttribute('aria-labelledby',views[tab].choice.id);
      for(const [id,v] of Object.entries(views)){
        v.choice.dataset.state=id===tab?'active':'inactive';
        v.choice.setAttribute('aria-selected',String(id===tab));
        v.choice.setAttribute('aria-controls',scroll.id);
        v.choice.tabIndex=id===tab?0:-1;
      }
      display();
      if(changed)scroll.scrollTop=views[tab].offset;
    }
    function showRoles(){
      if(activeRole){roles.textContent=round?reviewers[round]+'权限':'编辑与留言';return}
      roles.hidden=!current.some(item=>item.tab!=='comments'&&!item.manual);
      for(const choice of roles.children){
        const r=Number(choice.dataset.round),count=current.filter(item=>item.round===r).length;
        choice.textContent=reviewers[r]+' '+count;
        choice.disabled=r===2&&round===1&&!current.some(item=>item.second);
        choice.setAttribute('aria-pressed',String(r===round));
        choice.title=reviewers[r]+'，待审 '+count+' 条';
        choice.setAttribute('aria-label',choice.title);
      }
    }
    function activate(item){
      if(active&&active!==item){
        active.card.classList.remove('md-active');
        active.card.removeAttribute('aria-current');
      }
      active=item;
      if(item){
        item.card.classList.add('md-active');
        item.card.setAttribute('aria-current','true');
        views[tab].selected=item.key;
      }
    }
    const compare=(a,b)=>a.k-b.k||a.at-b.at||a.priority-b.priority||a.order-b.order;
    let groups=new Map();
    function display(){
      const notes=activeRole?comments.filter(n=>!n.parent?.rejected):comments;
      if(chapter&&!building)StudioSelection.annotate(chapter,analyses,notes,selections);
      const roots=activeRole?notes.map(n=>n.parent):notes;
      const items=[...new Set([...edits,...roots,...selections])];
      const groupTabs=new Map();
      if(activeRole&&chapter){
        groups=reviewGroups(chapter,items,[...notes,...selections],decisions);
        labels.passed=viewRound()===1?'进入二轮':'已通过';
        const counts={all:0,feedback:0,passed:0};
        for(const [item,key] of groups){
          counts[key]++;
          groupTabs.set(item.card,views[key].choice);
          const actions=item.card.querySelector(':scope > .md-actions');
          if(actions)actions.hidden=item.round!==viewRound();
        }
        for(const [key,{choice}] of Object.entries(views)){
          choice.replaceChildren(node('span','',labels[key]),node('span','md-count',String(counts[key])));
          choice.setAttribute('aria-label',labels[key]+' '+counts[key]);
          choice.title=labels[key]+' '+counts[key];
        }
        current=items.filter(item=>groups.get(item)===tab);
      }else current=items.filter(item=>
        tab==='all'||item.tab===tab||(tab==='comments'&&roots.includes(item)));
      if(related){
        const matches=current.filter(item=>related.has(item.key)||related.has(item.target?.key));
        if(matches.length)current=matches;
        else related=null;
      }
      current.sort(compare);
      const visible=new Set(current.map(item=>item.card));
      for(const card of [...cards.children])if(!visible.has(card))card.remove();
      // Avoid reparenting a focused textarea during a remote refresh.
      let cursor=cards.firstElementChild;
      for(const item of current){
        if(cursor!==item.card)cards.insertBefore(item.card,cursor);
        cursor=item.card.nextElementSibling;
      }
      issues.hidden=!!related||!['all','content'].includes(tab)||!issues.childElementCount;
      empty.hidden=!!current.length||!issues.hidden;
      empty.textContent=activeRole?'本章暂无'+labels[tab]:{all:'本章暂无审阅记录',content:'本章暂无内容修改',figures:'本章暂无插图建议',comments:'本章暂无评论'}[tab];
      activate(current.find(item=>item.key===views[tab].selected));
      showRoles();
      if(chapter&&!building)updateUnread?.(chapter,[...notes,...selections],heading,toggle,groupTabs);
    }
    function reveal(item,center=true){
      setOpen(true);
      if(activeRole){
        const key=groups.get(item);
        if(!key){onOtherRound?.();return}
        if(key!==tab)setTab(key);
      }else if(tab!=='all'&&tab!==item.tab)setTab(item.tab);
      activate(item);
      if(!center)return;
      const area=scroll.getBoundingClientRect(),target=item.card.getBoundingClientRect();
      scroll.scrollTop+=target.top-area.top-Math.max(0,(area.height-target.height)/2);
    }
    function filterCards(keys){
      if(!keys.size){clearFilter();return}
      let dest='all';
      if(activeRole){
        const matches=[...groups].filter(([item])=>keys.has(item.key)||keys.has(item.target?.key));
        if(!matches.length){
          if([...edits,...selections].some(item=>keys.has(item.key)&&!item.rejected))onOtherRound?.();
          clearFilter();return;
        }
        dest=matches.some(([,key])=>key===tab)?tab:matches[0][1];
      }
      if(!related)views[tab].offset=scroll.scrollTop;
      related=keys;
      setOpen(true);
      setTab(dest,true);
      activate(current[0]);
      scroll.scrollTop=0;
    }
    function selectBody(hits,keys,side){
      const matches=new Set(keys);
      // An underlined run can refer to several conversations at once.
      for(const note of comments){
        if(matches.has(note.key))matches.add(note.parent?.key||note.target.key||note.key);
      }
      for(const hit of hits){
        const {k,id,from,to}=hit;
        const items=edits.filter(item=>item.k===k&&item.tab==='content');
        if(id){
          const item=items.find(item=>item.id===id);
          if(item)matches.add(item.key);
        }else{
          for(const item of items)if(item.manual&&StudioManual.intersects(item.manual,chapter.rows[k],side,from,to))
            matches.add(item.key);
        }
      }
      filterCards(matches);
    }
    function selectFigure(k,id,compose=false){
      const item=edits.find(item=>item.k===k&&item.figure&&item.id===id);
      if(activeRole&&!groups.has(item)){
        if(item&&!item.rejected)onOtherRound?.(item.round);
        // A view switch recomputes groups synchronously. Never fall back
        // to another card on the same row or leave the previous one active.
        if(!groups.has(item)){activate(null);return false}
      }
      if(item){
        filterCards(new Set([item.key]));
        if(compose)item.card.querySelector(':scope > .md-compose .md-comment')?.focus();
      }
      return !!item;
    }
    function jump(item){
      activate(item);
      const target=item.target||item;
      if(narrow)setOpen(false);
      if(target.figure)locateFigure(target.k,target.id);
      else locate(target.k,target.fromB||0,target.fromA??target.fromB??0,target.manual?undefined:target.id);
    }
    function clickable(item,label){
      const card=item.card;
      card.tabIndex=0;card.setAttribute('aria-label',label);
      card.onkeydown=e=>{
        if(e.target!==card||e.isComposing||!['Enter',' '].includes(e.key))return;
        e.preventDefault();jump(item);
      };
      card.onclick=e=>{
        if(e.defaultPrevented||e.target.closest('button,input,textarea,a,summary,details,select,label,form,[contenteditable]'))return;
        const sel=document.getSelection();
        if(sel&&!sel.isCollapsed&&(card.contains(sel.anchorNode)||card.contains(sel.focusNode)))return;
        jump(item);
      };
    }
    function switchTo(r){
      if(r===round||r===2&&!current.some(item=>item.second))return;
      finishComment();round=r;update(chapter,analyses);
      if(active?.round===round)reveal(active);
      else{
        const first=current.find(item=>item.round===round);
        if(first)reveal(first);
      }
    }
    // A browser draft is distinct from a successful write or file download.
    let revision=0;
    function setFeedbackStatus({ok,message}) {
      status.classList.toggle('md-warning',!ok);
      status.textContent=message||(ok?'已暂存于此浏览器':'暂存失败，请提交修改意见');
      submit.title=ok?'提交全书修改意见':'重试提交修改意见';
    }
    async function submitFeedback() {
      if(submit.disabled)return;
      finishComment();
      const submitting=revision;
      submit.disabled=true;
      submit.textContent='提交中…';
      let result;
      try {result=await onSubmit()}
      catch {result={ok:false,message:'提交失败，请重试'};}
      submit.disabled=false;
      submit.textContent='提交修改意见';
      if(submitting===revision)setFeedbackStatus(result||{ok:false,message:'未完成提交，请重试'});
    }
    function addComment(item,root=null){
      const {id,k,card,manual}=item;
      const owner=chapter,role=round;
      const drafts=journal.get(owner);
      const token=(root?'reply:':'')+item.key+':'+role;
      const form=node('form','md-compose');
      form.dataset.slot='input-group';
      const field=node('textarea','md-comment');
      inputKeys.set(field,token);
      field.dataset.slot='input-group-control';field.rows=1;field.placeholder=root?'回复 '+author(root)+'…':item.figure?'评论这张图…':'写评论…';
      field.setAttribute('aria-label',name(k)+'，'+field.placeholder);
      field.value=drafts.get(token)||'';
      const send=button('md-post',root?'发送':'提交',root?'发送回复':'提交评论',()=>post());
      form.append(field,send);
      if(root){
        const toggle=button('md-reply','回复','回复 '+author(root),()=>{
          form.hidden=!form.hidden;
          toggle.setAttribute('aria-expanded',String(!form.hidden));
          if(!form.hidden)field.focus();
        });
        form.hidden=!field.value;
        toggle.setAttribute('aria-expanded',String(!form.hidden));
        card.append(toggle);
      }
      card.append(form);
      let composing=false;
      const sync=()=>{
        if(field.value)drafts.set(token,field.value);else drafts.delete(token);
        send.disabled=composing||!field.value.trim();
      };
      function post(){
        if(!field.value.trim())return true;
        if(composing||owner!==chapter||role!==round||!card.isConnected)return false;
        const payload={kind:'comment',posted:true,id,k,round:role,text:field.value.trim()};
        if(root){
          payload.replyTo=root.seq!=null?{kind:root.kind,seq:root.seq}:{kind:'legacy',round:root.round};
          if(root.editSeq)payload.editSeq=root.editSeq;
        }else if(manual?.editSeq>0)payload.editSeq=manual.editSeq;
        if(!onComment(payload))return false;
        revision++;
        field.value='';sync();draftStore?.save(owner,drafts);
        refreshComments();display();
        return true;
      }
      field.oninput=()=>{sync();draftStore?.save(owner,drafts)};
      field.oncompositionstart=()=>{composing=true;sync()};
      field.oncompositionend=()=>{composing=false;sync()};
      commentKeys(field,post);
      field.onfocus=()=>{
        const selected=root?[...comments,...selections].find(n=>n.key===item.key):item;
        activate(selected?.parent||selected);
      };
      form.onsubmit=e=>{e.preventDefault();post()};
      item.post=post;sync();
    }
    function addActions(item){
      const {id,k,round:stage,card}=item;
      if(stage!==round)return;
      const actions=node('div','md-actions');
      for(const accept of activeRole&&stage===1?[true,false,'discuss']:[true,false]){
        const text=accept==='discuss'?'待讨论':accept?'同意':'不同意';
        actions.append(button(accept==='discuss'?'md-discuss':accept?'md-accept':'md-reject',text,reviewers[stage]+'，'+text+name(k)+'的建议',event=>{
          if(event?.detail>1||round!==stage||(viewRound&&viewRound()!==stage)||!current.includes(item))return;
          finishComment();
          // A review and the comment typed directly below it travel together.
          const warn=message=>{
            let notice=card.querySelector('.md-action-warning');
            if(!notice){
              notice=node('p','md-action-warning');notice.setAttribute('role','alert');card.append(notice);
            }
            notice.textContent=message;
          };
          if(activeRole&&[...card.querySelectorAll('.md-thread textarea')].some(el=>el.value.trim())){
            warn('还有未发送的回复，请先发送或清空，再审阅。');return;
          }
          if(!item.post()){if(activeRole)warn('留言尚未提交，请检查同步状态后重试。');return}
          activate(item);
          const decide=item.figure?onDecideFigure:onDecide;
          if(!decide(id,accept,stage)){
            if(activeRole)warn('审阅尚未提交，请核对同步状态和当前轮次。');
            return;
          }
          if(onSubmit){
            revision++;setFeedbackStatus({ok:true,message:'审阅已更新，可提交全书意见'});
            if(active?.id===id)reveal(active);
          }
        }));
      }
      card.append(actions);
    }
    const summaries=new Map();
    function describeManual(item,element){
      const m=item.manual;
      element.textContent=m.summary;
      element.title='根据实际文字差异自动概括';
      const key=JSON.stringify([item.owner.id,item.key,m.before,m.after]);
      if(!summaries.has(key)){
        const task=new Promise(resolve=>setTimeout(resolve,1250)).then(()=>{
          if(!element.isConnected&&chapter!==item.owner)return null;
          if(!edits.some(x=>x.key===item.key&&x.manual?.after===m.after))return null;
          return StudioManual.summarize(m);
        }).catch(()=>null);
        summaries.set(key,task);
        task.then(result=>{if(!result)summaries.delete(key)});
      }
      summaries.get(key).then(result=>{
        if(result?.summary)element.textContent=result.summary;
        if(result?.source==='ai')element.title='设备端 AI 根据文字差异整理的摘要';
      });
    }
    function entry(item){
      const {k,id,ops,figure,manual}=item;
      const proposal=figure||proposals.get(id);
      const decision=decisions.get(id);
      const inactive=proposal?.requiresFigure&&decisions.get(proposal.requiresFigure)?.status==='rejected';
      const state=inactive?'inactive':figure?StudioReview.figureStatus(chapter,id):decision?.status;
      const stage=item.round=figure?(state==='pending'?1:['firstAccepted','discussion'].includes(state)?2:null):pending.get(id);
      item.second=stage===2||decision?.round===2;
      const rejected=item.rejected=state==='rejected'||state==='inactive';
      const kind=rejected?'rejected':stage?'assistant':'manual';
      const card=item.card=node('article','md-change md-'+kind);
      card.dataset.slot='card';card.dataset.k=String(k);card.dataset.kind=item.tab;card.dataset.id=id;
      if(manual?.editSeq)card.dataset.editSeq=String(manual.editSeq);
      if(stage)card.dataset.round=String(stage);
      if(!figure&&!rejected)card.dataset.stage=manual?manual.stage:
        stage===1?'pending':stage===2?'first':'second';
      const bar=node('div','md-bar');
      const label=state==='inactive'?(figure?'正文已恢复':'已恢复完整正文'):state==='discussion'?'待讨论 · 待二审':stage===2?'一审通过，待二审':stage===1?'待一审':
        rejected?(decision?.round===2?'二审不同意':decision?.round===1?'一审不同意':'已撤回'):
        manual?'手改':decision?.round===2?(activeRole?'二审已确认':'两审通过'):'已同意';
      const status=state==='discussion'?label:{pending:'待审',first:'一审通过',second:'二审已确认'}[card.dataset.stage];
      const badge=node('span','md-origin md-'+kind,status?(manual?'手改 · ':'')+status:label);
      badge.dataset.slot='badge';bar.dataset.slot='card-header';
      bar.append(node('b','',name(k)+(figure?' · 插图':'')),badge);
      card.append(manual?byline(author(manual),manual.at):byline('Codex',null,true),bar);
      clickable(item,name(k)+(figure?'的插图':'的内容修改'));
      if(figure?.title)card.append(node('h3','md-figure-title',figure.title));
      if(manual){
        const summary=node('p','md-action detail-note');
        describeManual(item,summary);
        card.append(summary);
      }else{
        const note=proposal?.note||(figure?'':brief(ops,''));
        if(note)card.append(explanation('md-action detail-note',note,figure));
      }
      if(rejected&&proposal){
        const preview=node('details','md-preview');
        preview.append(node('summary','',figure?'回看已撤回的插图':'回看已撤回的建议'));
        if(figure)preview.ontoggle=()=>{
          if(preview.open&&preview.children.length===1)preview.append(StudioFigures.render(figure));
        };
        else preview.append(node('p','',proposal.after||'建议删除这段文字。'));
        card.append(preview);
      }
      if(!manual&&reviewHistory){
        const history=reviewHistory(chapter,item);
        if(history.querySelector('.sh-log'))card.append(history);
      }
      addComment(item);
      if(stage)addActions(item);
      return card;
    }
    let replies=new Map();
    function attachThread(item){
      const root=item.note,selection=root.kind==='selection';
      const id=selection?'selection-'+root.seq:root.id;
      const key=item.key,card=item.card;
      const existing=card.querySelector('.md-thread');
      const host=existing||node('section','md-thread');
      const list=host.firstElementChild||node('div','md-replies');
      const rows=[],ordered=[],children=new Map();
      for(const reply of replies.get(key)||[]){
        const parent=reply.editorTarget?.seq;
        if(parent!=null&&parent!==root.seq){
          if(!children.has(parent))children.set(parent,[]);
          children.get(parent).push(reply);
        }else ordered.push(reply);
      }
      for(const reply of ordered.flatMap(r=>[r,...(children.get(r.seq)||[])])){
        if(reply.k!==item.k||reply.id!==id||reply.editSeq!==root.editSeq)continue;
        const row=node('div','md-response');
        row.dataset.seq=String(reply.seq);
        row.append(byline(author(reply),reply.at));
        if(activeRole){
          const target=reply.editorTarget;
          if(target)row.dataset.editorReply=String(target.seq);
          row.append(node('div','md-note-source',target?
            '编辑反馈 · 回复 '+target.author+' #'+target.seq:'回复 '+author(root)));
        }
        row.append(reply.editorTarget?explanation('md-note-text',reply.text,reply):node('p','md-note-text',reply.text));
        rows.push(row);
      }
      list.replaceChildren(...rows);
      // A selection card survives redraws. Retain its live reply editor.
      if(existing&&host.dataset.round===String(round))return;
      host.dataset.round=String(round);
      host.replaceChildren(list);
      if(!item.unlinked&&!item.removed&&(!activeRole||selection||root.posted===true)){
        addComment({...item,id,card:host},root);
      }
      if(!existing)card.append(host);
    }
    function refreshComments(){
      const c=chapter;
      const posts=listComments?listComments(c):[
        ...(StudioReview.committed(c).comments||[]),
        ...(c.posts||[])
      ];
      const previous=new Map(comments.map(n=>[n.key,n]));
      const seen=new Set(),archives=new Map();comments=[];replies=new Map();
      for(const note of posts){
        const key='comment:'+(note.seq??('old:'+note.id+':'+note.round));
        if(seen.has(key)||!note.text?.trim())continue;
        seen.add(key);
        if(note.replyTo){
          const ref=note.replyTo;
          const parent=ref.kind==='legacy'?'comment:old:'+note.id+':'+ref.round:ref.kind+':'+ref.seq;
          if(!replies.has(parent))replies.set(parent,[]);
          replies.get(parent).push(note);
          continue;
        }
        const id=note.id;
        const figure=c.figures?.find(f=>f.id===id),proposal=proposals.get(id);
        const position=note.k??figure?.k??proposal?.k??edits.find(x=>x.id===id)?.k;
        const unlinked=!Number.isInteger(position)||!c.rows[position];
        const k=unlinked?c.rows.length:position;
        const match=edits.find(x=>x.id===id&&(!activeRole?
          !note.editSeq||x.manual?.editSeq===note.editSeq:
          x.k===k&&(x.manual?!!note.editSeq&&x.manual.editSeq===note.editSeq:note.editSeq==null)));
        const target=match||
          {id,k,figure,fromB:proposal?.start||0,manual:id.startsWith('manual-')};
        if(activeRole){
          // Keep the original event (and its reply/draft key) separate from its visual parent.
          const batch=note.editSeq?events(c).find(e=>e.kind==='edit'&&e.k===k&&e.seq===note.editSeq):null;
          const old=events(c).filter(e=>e.seq>note.seq&&e.kind==='proposal')
            .flatMap(e=>e.changes||[]).find(x=>x.id===id&&x.k===k&&x.previous);
          const original=old?.previous||events(c).find(e=>e.seq>note.seq&&e.kind==='proposal'&&
            e.figureIds?.includes(id))?.previousFigures?.find(f=>f.id===id&&f.k===k);
          const person=target.manual?author(match?.manual||batch||{}):'Codex';
          let parent=match;
          if(!parent){
            const key=JSON.stringify(['archive',id,k,note.editSeq]);
            parent=archives.get(key);
            if(!parent){
              const card=node('article','md-change md-archive');
              card.dataset.slot='card';card.dataset.kind='comments';card.dataset.parent=id;card.dataset.k=String(k);
              const label=unlinked?'旧留言 · 原位置待核':name(k)+' · 历史'+
                (target.manual?'手改':figure||old?.kind==='figure'||id.startsWith('fig-')?'插图':'建议');
              card.append(byline(person,batch?.at,!target.manual),node('b','md-bar',label));
              const context=proposal||figure||original;
              if(context?.title||context?.note)card.append(explanation('md-action detail-note',context.title||context.note));
              parent={key,k,card,rejected:decisions.get(id)?.status==='rejected',tab:'comments',at:target.fromB,priority:1,order:comments.length,target};
              if(!unlinked)clickable(parent,label);
              archives.set(key,parent);
            }
          }
          const prior=previous.get(key);
          const card=prior?.parent===parent?prior.card:node('div','md-note md-inline');
          card.dataset.parent=id;card.dataset.k=String(k);
          if(note.seq!=null)card.dataset.seq=String(note.seq);
          const item={key,k,unlinked,note:{...note,kind:'comment'},card,target,parent,removed:!proposal&&!figure&&!target.manual};
          if(!card.childElementCount){
            const label='回复 '+person+(note.round===1?' · 一审':note.round===2?' · 二审':'');
            card.append(byline(author(note),note.at),node('div','md-note-source',label));
            if(original){
              const preview=node('details','md-preview');
              preview.append(node('summary','','查看当时的建议'),original.note?
                explanation('',original.note):node('p','',original.title||original.after||''));
              if(original.items)preview.ontoggle=()=>{
                if(preview.open&&preview.children.length===2)preview.append(StudioFigures.render(original));
              };
              card.append(preview);
            }
            card.append(node('p','md-note-text',note.text));
          }
          if(card.parentNode!==parent.card)parent.card.insertBefore(card,parent.card.querySelector(':scope > .md-compose'));
          comments.push(item);
          continue;
        }
        const card=node('article','md-change md-note');
        card.dataset.slot='card';card.dataset.kind='comments';card.dataset.parent=id;card.dataset.k=String(k);
        if(note.seq!=null)card.dataset.seq=String(note.seq);
        const item={key,k,unlinked,note:{...note,kind:'comment'},tab:'comments',card,at:target.at??target.fromB??0,priority:1,order:comments.length,target};
        const title=(unlinked?'旧留言 · 原位置待核':name(k))+(figure?' · 插图':' · 内容')+(note.round===1?' · 一审意见':note.round===2?' · 二审意见':'评论');
        card.append(byline(author(note),note.at),node('div','md-note-source',title),node('p','md-note-text',note.text));
        if(unlinked)card.setAttribute('aria-disabled','true');
        else clickable(item,title);
        comments.push(item);
      }
      if(activeRole)for(const prior of previous.values())if(!seen.has(prior.key))prior.card.remove();
      for(const item of comments)attachThread(item);
      if(!building)for(const item of selections)attachThread(item);
    }
    let waitingSelection;
    function setSelections(items){
      selections=items.map((item,index)=>{
        item.card.dataset.slot='card';item.card.dataset.kind='comments';
        const result={...item,tab:'comments',priority:1,order:index,at:item.from??0};
        item.card.onscactivate=()=>activate(result);
        attachThread(result);
        return result;
      });
      if(!building&&chapter){display();revealNewSelection()}
    }
    function revealNewSelection(){
      const newest=selections.at(-1);
      if((activeRole||tab==='comments')&&waitingSelection!=null&&newest?.note.seq>waitingSelection){
        waitingSelection=null;
        reveal(newest);
      }
    }
    function showSelection(previous=0){
      waitingSelection=previous;
      setOpen(true);setTab('comments');revealNewSelection();
    }
    function update(c,source,k){
      const changed=chapter!==c,all=changed||!Number.isInteger(k);
      building=true;chapter=c;analyses=source;
      if(changed){
        if(activeRole)tab='all';
        related=null;waitingSelection=null;edits=[];selections=[];comments=[];active=null;issues.open=false;
        summaries.clear();scroll.scrollTop=0;
        for(const view of Object.values(views)){view.selected=null;view.offset=0}
        if(!journal.has(c))journal.set(c,draftStore?.load(c)||new Map());
        round=activeRole?.()||(!activeRole?1:0);
        caption.textContent='第 '+c.id+' 章';
      }
      proposals=new Map((c.suggestions||[]).map(p=>[p.id,p]));
      pending=new Map(StudioReview.pending(c).map(p=>[p.id,p.round||1]));
      decisions=new Map(StudioReview.committed(c).decisions.map(d=>[d.id,d]));
      if(all){
        const conflicts=StudioReview.conflicts(c);
        issues.replaceChildren();
        if(conflicts.length)issues.append(node('summary','',conflicts.length+' 条建议未应用，已保留你的文字'),
          ...conflicts.map(p=>node('p','',name(p.k)+'　'+p.reason)));
      }
      const prior=new Map(edits.map(item=>[item.key,item]));
      const next=all?[]:edits.filter(item=>item.k!==k);
      const include=(item,tab,key,at=0)=>{
        const previous=prior.get(key);
        if(previous&&(!activeRole||previous.rejected===(decisions.get(item.id)?.status==='rejected'))&&previous.card.contains(document.activeElement)&&document.activeElement.classList.contains('md-comment')){
          next.push(previous);return;
        }
        Object.assign(item,{tab,key,at,priority:0,order:next.length,owner:c});
        entry(item);next.push(item);
      };
      const group=i=>{
        for(const item of describe(i,source[i])){
          if(item.id&&decisions.get(item.id)?.status!=='manual')include(item,'content','text:'+item.id,item.fromB);
        }
        for(const p of proposals.values()){
          if(p.k!==i||next.some(item=>item.id===p.id))continue;
          if(['accepted','rejected'].includes(decisions.get(p.id)?.status)||decisions.get(p.requiresFigure)?.status==='rejected')
            include({k:i,id:p.id,fromA:p.start,fromB:p.start,ops:[p]},'content','text:'+p.id,p.start);
        }
        for(const figure of c.figures||[])if(figure.k===i)
          include({k:i,id:figure.id,figure},'figures','figure:'+figure.id,Number.MAX_SAFE_INTEGER);
      };
      if(all)c.rows.forEach((_,i)=>group(i));else group(k);
      const context=colorContext(c,k);
      for(const m of StudioManual.records(c,events(c),source)){
        if(!all&&m.k!==k)continue;
        m.stage=StudioManual.stageOf(m,context);
        include({k:m.k,id:m.id,fromA:m.fromA??m.fromB,fromB:m.fromB,manual:m},
          'content',m.id+':'+(m.editSeq||'legacy:'+m.fromB),m.fromB);
      }
      edits=next;
      refreshComments();onUpdate?.();building=false;
      setTab(tab,true);layout();revealNewSelection();
    }
    function rememberReview(){
      const offset=scroll.scrollTop,key=active?.key,filtered=related?.has(key);
      const top=active?.card.getBoundingClientRect().top;
      const field=document.activeElement,token=inputKeys.get(field);
      const range=token&&[field.selectionStart,field.selectionEnd,field.selectionDirection];
      if(token)field.blur();
      return ()=>{
        const item=edits.find(i=>i.key===key);
        if(item&&groups.has(item)&&groups.get(item)!==tab&&filtered&&item.figure){
          related=new Set([key]);setTab(groups.get(item),true);
        }
        if(item&&current.includes(item))activate(item);
        scroll.scrollTop=offset;
        if(active?.key===key&&active&&top!=null)scroll.scrollTop+=active.card.getBoundingClientRect().top-top;
        if(token){
          const input=[...cards.querySelectorAll('.md-comment')].find(el=>inputKeys.get(el)===token);
          if(input){input.focus({preventScroll:true});input.setSelectionRange(...range)}
        }
      }
    }
    function changeReviewRound(){
      related=null;
      for(const view of Object.values(views)){view.selected=null;view.offset=0}
      setTab('all',true);scroll.scrollTop=0;
    }
    return {update,setOpen,rememberReview,changeReviewRound,colorContext,trackInput,useDraftStore:store=>{draftStore=store},selectBody,selectFigure,clearFilter,setTab,getTab:()=>tab,getRound:()=>round,setFeedbackStatus,
      setSelections,showSelection,hasDrafts:()=>[...journal.values()].some(drafts=>[...drafts.values()].some(s=>s.trim()))};
  }
  return {mount,proposalNote,byline,commentKeys};
})();

;
// One session owns one in-memory queue. Never restore changes from another
// browser session or apply an edit to a newer chapter version without review.
globalThis.StudioRemote=(()=>{
  'use strict';
  const unique=()=>Array.from(crypto.getRandomValues(new Uint8Array(16)),x=>x.toString(16).padStart(2,'0')).join('');
  function create(session,ui){
    const user=session.user, role=user.roles?.find(r=>r===1||r===2)||0;
    const controller=new AbortController(),myNotes=new Map(),queue=[];
    let current=null, version=-1, events=[], active=true, saving=false, failure=null;
    let timer,watcher,polling=false,opening=false,flushing,remoteWaiting=false;
    let refreshing=false,generation=0;
    const request=(path,options)=>session.request(path,{...options,signal:controller.signal});
    const endpoint=id=>'/api/chapters/'+encodeURIComponent(id);
    const dirty=()=>queue.length>0;
    function status(){
      if(!active)return;
      ui.status({version,dirty:dirty(),saving,opening,failure,remoteWaiting});
    }
    function lock(){
      ui.lock(opening||queue.some(op=>op.kind==='review')&&!failure);
    }
    function install(c,snapshot){
      const {rows,review}=snapshot;
      if(!Number.isSafeInteger(snapshot.version)||snapshot.version<0||
         !Array.isArray(rows)||rows.length!==c.rows.length||
         !rows.every(v=>typeof v==='string')||review?.version!==1||!Array.isArray(snapshot.events))
        throw Error('章节数据不完整，请重新载入。');
      current=c;
      version=snapshot.version;
      events=snapshot.events;
      myNotes.clear();
      for(const n of review.comments||[])if(n.actor?.id===user.id)myNotes.set(n.id,n.text);
      c.rows.forEach((r,k)=>{r.b=rows[k]});
      StudioReview.init(c,review);
      ui.stats?.(c,snapshot,true);
      remoteWaiting=false;
      failure=null;
    }
    function schedule(){
      clearTimeout(timer);
      if(!failure)timer=setTimeout(flush,500);
    }
    function push(op){
      if(!active||!current||opening)return false;
      const last=queue.at(-1);
      if(last&&!last.requestId&&!op.posted&&!last.posted&&op.editBatch===last.editBatch&&['edit','comment'].includes(op.kind)&&op.kind===last.kind&&last.k===op.k&&last.id===op.id){
        last.text=op.text;
      }else queue.push(op);
      status();
      if(op.kind==='review'||op.kind==='selection'||op.posted){lock();flush()}else schedule();
      return true;
    }
    function edit(k,text,editBatch){return push({kind:'edit',k,text,editBatch})}
    function post({id,k,text,editSeq,replyTo}){
      if(failure?.conflict||!text.trim())return false;
      const op={kind:'comment',posted:true,k,id,text,...(editSeq?{editSeq}:{})};
      if(replyTo!==undefined){
        if(!Number.isSafeInteger(replyTo?.seq)||replyTo.seq<1||
           !['selection','comment'].includes(replyTo.kind))return false;
        op.replyTo={kind:replyTo.kind,seq:replyTo.seq};
      }
      return push(op);
    }
    function comment(k,id,text){
      if(!push({kind:'comment',k,id,text}))return false;
      myNotes.set(id,text);
      return true;
    }
    function selection({side,k,start,endK,end,quote,text}){
      if(failure?.conflict)return false;
      return push({kind:'selection',side,k,start,endK,end,quote,text});
    }
    function review(k,id,round,accept){
      if(failure||role!==round||!role||queue.some(op=>op.kind==='review'))return false;
      if(accept==='discuss')return round===1&&push({kind:'review',k,id,round,action:'discuss'});
      return typeof accept==='boolean'&&push({kind:'review',k,id,round,accept});
    }
    function localInputs(){
      const items=new Map();
      for(const op of queue)items.set(op.kind==='selection'||op.posted?op:op.kind+':'+(op.id||op.k),{...op});
      return [...items.values()];
    }
    async function flush(){
      clearTimeout(timer);
      if(!active||failure?.conflict)return false;
      if(saving)return flushing;
      if(!dirty())return true;
      failure=null;saving=true;status();lock();
      flushing=(async()=>{
        let lastState;
        try{
          while(active&&queue.length){
            const op=queue[0];
            if(!op.requestId)Object.assign(op,{requestId:unique(),baseVersion:version});
            const path=endpoint(current.id);
            try{
              lastState=await request(path+'/ops',{method:'POST',body:{...op}});
            }catch(error){
              if(error.status===409&&error.code==='COMMITTED_CONFLICT'){
                // The request was committed. Never replay later inputs on a
                // newer base, even if they arrive while fetching the snapshot.
                if(queue.length>1){queue.shift();throw error}
                lastState=error.current||await request(path);
              }else{
                if(error.code!=='NO_CHANGE')throw error;
                lastState=error.current||await request(path);
                if(lastState.version!==version)throw error;
              }
            }
            if(!active)return false;
            if(!Number.isSafeInteger(lastState.version)||lastState.version<version)
              throw Error('服务未返回有效版本，请重试。');
            queue.shift();
            // Older servers return the latest chapter on an idempotent retry.
            if(lastState.version>op.baseVersion+1 && queue.length)
              throw Object.assign(Error('内容已更新，请重新核对。'),{status:409});
            version=lastState.version;
          }
          if(active&&lastState){
            const same=current.rows.every((row,k)=>lastState.rows[k]===row.b);
            const previous=events.at(-1)?.seq;
            install(current,lastState);
            ui.received({same,events:events.filter(e=>previous==null||e.seq>previous)});
          }
          return active;
        }catch(error){
          if(active){
            failure={conflict:error.status===409||error.status===403||error.status===400||error.status===422,
              message:error.message||'无法连接协作服务。'};
            if(failure.conflict)ui.issue(failure,localInputs());
          }
          return false;
        }finally{
          saving=false;
          if(active){lock();status()}
        }
      })();
      return flushing;
    }
    async function open(c,pos){
      if(!active||opening||!c)return false;
      if(current===c){ui.draw(c,pos);return true}
      if(dirty()&&!await flush()){
        if(active)ui.issue(failure,localInputs());
        return false;
      }
      if(!active||dirty()||opening)return false;
      opening=true;lock();status();
      try{
        const state=await request(endpoint(c.id));
        if(!active)return false;
        install(c,state);ui.draw(c,pos);
        return true;
      }catch(error){
        if(active)ui.notice(error.message||'读取章节失败，请重试。');
        return false;
      }finally{
        opening=false;
        if(active){lock();status()}
      }
    }
    async function poll(){
      if(!active||!current||opening||refreshing||polling||dirty()||saving||ui.hidden())return;
      const c=current,base=version,stamp=generation;
      polling=true;
      try{
        const state=await request(endpoint(c.id)+'?since='+base);
        if(!active||current!==c||opening||dirty()||saving||base!==version||stamp!==generation)return;
        if(state.version>base&&!state.unchanged){
          if(ui.editing()){ui.stats?.(c,state);remoteWaiting=true;status();return}
          install(c,state);
          ui.received({same:false,events:[],remote:true});
        }
        if(failure?.poll){
          if(state.unchanged)ui.stats?.(c,state,true);
          failure=null
        }
      }catch(error){
        if(active&&current===c&&!dirty()&&stamp===generation){
          ui.stats?.(c,null);
          failure={poll:true,message:'暂时无法刷新，请重试。'}
        }
      }finally{polling=false;status()}
    }
    // Refresh is read-only. Stage a complete book before changing any live
    // object: /api/book owns the art, chapter snapshots own edits and replies.
    async function refresh(chapters){
      if(!active||!current||refreshing)return;
      const c=current,base=version;
      const busy=()=>!active||opening||saving||dirty()||failure?.conflict||c!==current||base!==version;
      const retained='有未同步输入或章节已切换，已保留本地内容，请稍后重试。';
      if(busy()){ui.notice(retained);return}
      refreshing=true;generation++;
      ui.refreshing(true);
      try{
        const sources=(await request('/api/book')).chapters;
        if(!Array.isArray(sources)||sources.length!==chapters.length)throw Error();
        const staged=[];
        for(let i=0;i<chapters.length;i+=2){
          if(busy()){if(active)ui.notice(retained);return}
          const batch=await Promise.all(chapters.slice(i,i+2).map(async target=>{
            const source=sources.find(x=>x.id===target.id);
            const snapshot=await request(endpoint(target.id));
            if(!source||source.rows.length!==target.rows.length||!Array.isArray(source.figures)||
               !Array.isArray(source.suggestions)||!Array.isArray(snapshot.rows)||
               snapshot.rows.length!==source.rows.length||!snapshot.rows.every(s=>typeof s==='string')||
               snapshot.review?.version!==1||!Array.isArray(snapshot.events)||
               snapshot.version!==snapshot.events.length||snapshot.events.some((e,i)=>
                 e.seq!==i+1||e.version!==e.seq||(e.chapter!=null&&e.chapter!==target.id))||
               snapshot.version<ui.minVersion(target))throw Error();
            const model={...source,rows:source.rows.map((row,k)=>({...row,b:snapshot.rows[k]}))};
            StudioReview.init(model,snapshot.review);
            return {target,model,snapshot};
          }));
          staged.push(...batch);
        }
        // Detect a concurrent source replacement during the chapter reads.
        if(JSON.stringify(sources)!==JSON.stringify((await request('/api/book')).chapters))throw Error();
        if(busy()){if(active)ui.notice(retained);return}
        const here=staged.find(x=>x.target===c);
        if(here.snapshot.version<base)throw Error();
        const restore=ui.prepareRefresh(here.model);
        if(!restore)return;
        for(const {target,model,snapshot} of staged){
          // Optional book metadata can be removed without a chapter event.
          if(!Object.hasOwn(model,'displayLabels'))delete target.displayLabels;
          Object.assign(target,model);
          if(target===c)install(c,snapshot);
          else {StudioReview.init(target,snapshot.review);ui.stats(target,snapshot,true)}
        }
        restore();
        ui.notice('已刷新全书审阅进度和当前章节。');
      }catch{
        if(active)ui.notice('刷新失败，请检查连接后再次点击刷新。');
      }finally{
        refreshing=false;
        if(active){ui.refreshing(false);status()}
      }
    }
    // Triggered only by the explicit "load server version" conflict choice.
    // Keep local inputs accessible for manual comparison, but never resubmit
    // them onto new text automatically.
    async function reload(){
      if(!active||opening||saving||!failure?.conflict)return false;
      const retained=localInputs();
      opening=true;lock();
      try{
        const state=await request(endpoint(current.id));
        if(!active)return false;
        install(current,state);
        queue.length=0;
        ui.received({same:false,remote:true,events:[]});
        ui.recovered(retained);
        return true;
      }catch(error){
        if(active)ui.notice(error.message||'尚未载入新版本，本次输入仍保留。');
        return false;
      }finally{opening=false;lock();status()}
    }
    async function start(){
      const data=await request('/api/book');
      if(!active)return;
      if(!Array.isArray(data?.chapters)||!data.chapters.length)throw Error('无法读取章节。');
      for(const c of data.chapters){
        if(!/^\d{2}$/.test(c.id))throw Error('章节编号无效。');
        StudioReview.init(c);
      }
      ui.book(data.chapters);
      if(!await open(data.chapters[0]))throw Error('章节载入失败，请重试。');
      if(active)watcher=setInterval(poll,10000);
    }
    function dispose(){
      active=false;clearInterval(watcher);clearTimeout(timer);controller.abort();
      myNotes.clear();queue.length=0;events=[];current=null;
    }
    return Object.freeze({start,open,edit,review,comment,post,selection,status,dirty,flush,poll,refresh,reload,dispose,user,role,
      note:id=>myNotes.get(id)||'',get events(){return events},
      check:()=>failure?.conflict?ui.issue(failure,localInputs()):dirty()?flush():poll()});
  }
  return {create};
})();

;
// Pure read model. Pass the matching /api/book chapter, /api/chapters/:id
// snapshot and authenticated session.user. Never infer a vote from a comment.
// Missing entries mean ineligible or unverified. Only a non-null commentSeq
// on an eligible item is evidence of this reviewer's current-round comment.
globalThis.StudioCommentReview=(()=>{
 'use strict';
 const list=Array.isArray;
 const nonempty=s=>typeof s==='string'&&!!s.trim();
 function current(chapter,state,user){
  const result=new Map();
  const round=user?.role==='first'?1:user?.role==='second'?2:0;
  if(!round||!nonempty(user?.id)||!list(user.roles)||!user.roles.includes(round))return result;
  return collect(chapter,state,user.id,round);
 }
 // Shared work queue uses the server-assigned role at posting time, not
 // the identity of the user currently viewing the chapter.
 function collect(chapter,state,actorId=null,onlyRound=0){
  const result=new Map();
  const {version,events,rows,review}=state||{};
  if(
     !nonempty(chapter?.id)||!list(chapter.rows)||!list(rows)||rows.length!==chapter.rows.length||
     !list(events)||version!==events.length||review?.version!==1||
     !list(review.pending)||!list(review.decisions)||!list(chapter.suggestions)||!list(chapter.figures)||
     (review.conflicts!=null&&!list(review.conflicts))||
     (state.chapter!=null&&state.chapter!==chapter.id))return result;
  if([review.pending,review.decisions,chapter.suggestions,chapter.figures,review.conflicts||[]]
   .some(group=>group.some(item=>!nonempty(item?.id))||
    new Set(group.map(item=>item.id)).size!==group.length))return result;
  // The server appends exactly one event per revision. Gaps and conflicting
  // duplicate sequences cannot establish the most recent revision.
  if(events.some((e,i)=>e?.seq!==i+1||e.version!==e.seq||
      (e.chapter!=null&&e.chapter!==chapter.id)))return result;
  const blocked=new Set((review.conflicts||[]).map(d=>d.id));
  const decisions=new Map(review.decisions.map(d=>[d.id,d]));
  const pending=new Map(review.pending.map(p=>[p.id,p]));
  const textRows=new Map(),sources=new Map(),seen=new Set();
  function include(p,figure){
   const {id,k}=p;
   if(seen.has(id))return blocked.add(id);
   seen.add(id);
   if(!nonempty(id)||blocked.has(id)||!Number.isInteger(k)||typeof rows[k]!=='string')return;
   if(figure&&chapter.suggestions.some(q=>q.requiresFigure===id&&decisions.get(q.id)?.status==='rejected'))return;
   const d=decisions.get(id);
   if(d&&(d.k!==k||!['firstAccepted','discussion'].includes(d.status)||d.round!==1))return;
   const round=d?2:1;
   if(onlyRound&&round!==onlyRound)return;
   if(!figure){
    const live=pending.get(id);
    if(!live||live.k!==k||live.round!==round||typeof live.after!=='string'||
       typeof p.after!=='string'||typeof p.before!=='string'||
       !Number.isInteger(live.start)||live.start<0||!rows[k].startsWith(live.after,live.start))return;
    if(!textRows.has(k))textRows.set(k,[]);
    textRows.get(k).push(id);
   }
   sources.set(id,p);
   result.set(id,{k,figure,round,revisionSeq:0,commentSeq:null});
  }
  chapter.suggestions.forEach(p=>include(p,false));
  chapter.figures.forEach(p=>include(p,true));
  const firstPass=new Map(),fragments=new Map();
  function reset(id,seq){
   const item=result.get(id);
   if(!item)return;
   item.revisionSeq=seq;
   item.commentSeq=null;
   delete item.linkedTask;
  }
  // Track the surviving proposal through hand edits on its row. External
  // typing shifts an anchor without changing the suggestion. Reuse the
  // editor's residual-change rules on a separate, one-row scratch model.
  function edit(e){
   for(const id of textRows.get(e.k)||[]){
    const item=result.get(id);
    if(!item||e.seq<=item.revisionSeq)continue;
    const p=fragments.get(id)||sources.get(id);
    const start=typeof e.before==='string'&&p.after?e.before.indexOf(p.after):-1;
    if(start<0||start!==e.before.lastIndexOf(p.after)||typeof e.text!=='string'){
     reset(id,e.seq);fragments.delete(id);continue;
    }
    const scratch={rows:[{a:e.before,b:e.before,j:0}],suggestions:[]};
    const entry={...p,k:0,start,round:1};
    StudioReview.init(scratch,{version:1,pending:[entry],texts:{0:e.before}});
    StudioReview.edit(scratch,0,e.text);
    const next=StudioReview.pending(scratch)[0];
    if(!next||next.before!==p.before||next.after!==p.after)reset(id,e.seq);
    if(next)fragments.set(id,next);
    else fragments.delete(id);
   }
  }
  // Only an explicit, exact inverse restores a previous art revision.
  const undone=new Set(),intervals=[];
  for(const rollback of events){
   if(rollback.kind!=='proposal'||rollback.action!=='art-attach'||rollback.operation!=='rollback')continue;
   const op=events[rollback.rollbackOf-1],ids=rollback.figureIds;
   if(!op||op.seq!==rollback.rollbackOf||op.seq>=rollback.seq||op.kind!=='proposal'||
      op.action!=='art-attach'||op.operation!=='apply'||undone.has(op.seq)||
      !list(ids)||!list(op.figureIds)||new Set(ids).size!==ids.length||
      op.figureIds.length!==ids.length||!ids.every(id=>op.figureIds.includes(id)))continue;
   if(events.slice(op.seq,rollback.seq-1).some(e=>e.kind==='proposal'&&
      (ids.includes(e.id)||e.figureIds?.some(id=>ids.includes(id))||e.changes?.some(x=>ids.includes(x.id)))))continue;
   undone.add(op.seq);undone.add(rollback.seq);
   intervals.push({ids,start:op.seq,end:rollback.seq});
  }
  // Reversing a complete batch restores the previous feedback only when
  // no edit, vote, comment or unrelated proposal intervened.
  for(const rollback of events){
   if(rollback.kind!=='proposal'||rollback.action!=='batch'||rollback.operation!=='rollback')continue;
   const op=events[rollback.rollbackOf-1];
   if(!op||op.seq!==rollback.rollbackOf||op.seq>=rollback.seq||op.kind!=='proposal'||
      op.action!=='batch'||op.operation!=='apply'||undone.has(op.seq)||
      !list(op.changes)||!list(rollback.changes)||op.changes.length!==rollback.changes.length)continue;
   const gap=events.slice(op.seq,rollback.seq-1);
   if(gap.length&&!(gap.length===2&&gap[0].action==='art-attach'&&gap[1].rollbackOf===gap[0].seq&&
      gap.every(e=>undone.has(e.seq))))continue;
   const keys=new Map(op.changes.map(x=>[x?.id,x?.k]));
   if(keys.size!==op.changes.length||!rollback.changes.every(x=>nonempty(x?.id)&&Number.isInteger(x.k)&&
      keys.get(x.id)===x.k&&keys.delete(x.id)))continue;
   undone.add(op.seq);undone.add(rollback.seq);
  }
  // Index content revisions first. Notes, comments and activity on other
  // items in the same row do not advance an item's revision.
  for(let i=events.length-1;i>=0;i--){
   const e=events[i];
   if(e.kind!=='proposal'||undone.has(e.seq))continue;
   if(e.action==='notes-apply')continue;
   if(e.action==='art-attach'&&list(e.figureIds)){
    for(const id of e.figureIds)if(result.get(id)?.revisionSeq===0)reset(id,e.seq);
   }else if(e.action==='batch'&&list(e.changes)){
    for(const change of e.changes){
     if(!nonempty(change?.id))return new Map();
     const p=sources.get(change.id);
     if(!p||result.get(change.id).revisionSeq)continue;
     if(change.k!==p.k){blocked.add(p.id);continue}
     if(change.action==='withdraw'){blocked.add(p.id);continue}
     const old=change.previous;
     if(change.action==='revise'&&old?.id===p.id&&old.k===p.k&&
        typeof p.before==='string'&&typeof p.after==='string'&&
        old.before===p.before&&old.after===p.after)continue;
     reset(p.id,e.seq);
    }
   }else if(nonempty(e.id)){
    if(result.get(e.id)?.revisionSeq===0)reset(e.id,e.seq);
   }else return new Map();
  }
  // Legacy selections have no round. Only use the same account's unambiguous
  // server-issued history in this chapter. A recorded member (0) stays a member.
  const roles=new Map();
  for(const e of events){
   if(!['review','comment','selection'].includes(e.kind)||!nonempty(e.actor?.id)||![0,1,2].includes(e.round))continue;
   if(!roles.has(e.actor.id))roles.set(e.actor.id,new Set());
   roles.get(e.actor.id).add(e.round);
  }
  function postedRound(e){
   if(e.round!==undefined||e.kind!=='selection')return e.round;
   const known=roles.get(e.actor.id);
   return known?.size===1?[...known][0]:0;
  }
  // Resolve exactly as the reader does, on an isolated model of the committed
  // snapshot. Use proposal spans, not the wider painted sentence or entire row.
  let model;
  const ranges=new Map(),linked=new Map();
  function rowRanges(k){
   if(ranges.has(k))return ranges.get(k);
   const {a,b}=model.rows[k],out=[],ops=StudioReview.diff(model,k);
   const add=(id,side,from,to)=>{if(to>from)out.push({id,side,from,to})};
   for(const id of textRows.get(k)||[]){
    const p=pending.get(id),source=sources.get(id);
    add(id,'b',p.start,p.start+p.after.length);
    if(!p.partial&&source.base===a&&a.startsWith(p.before,source.start)&&p.before===source.before)
     add(id,'a',source.start,source.start+p.before.length);
    for(const op of ops.filter(o=>o.id===id)){
     add(id,'a',op.fromA,op.toA);
     if(!/[\r\n\u2028\u2029]/.test(b.slice(op.fromB,op.toB)))continue;
     // The last newline can end the proposal immediately before its visible
     // head. Do not extend across another edit or a sentence terminator.
     for(const [side,line,start] of [['a',a,op.toA],['b',b,op.toB]]){
      if(side==='a'&&a[start]!==b[op.toB])continue;
      const stop=ops.find(other=>other!==op&&other.fromB>=op.toB);
      let end=start,n=0;
      for(const ch of line.slice(start,stop?.[side==='a'?'fromA':'fromB'])){
       if(/[\r\n\u2028\u2029]/.test(ch))break;
       end+=ch.length;
       if(!/\s/u.test(ch))n++;
       if(n===6||/[。！？!?；;…｡．.]/u.test(ch))break;
      }
      add(id,side,start,end);
     }
    }
   }
   ranges.set(k,out);return out;
  }
  function selectionIds(root){
   if(linked.has(root.seq))return linked.get(root.seq);
   const ids=new Set();
   linked.set(root.seq,ids);
   if(!globalThis.StudioSelection||!nonempty(root.text)||!nonempty(root.quote))return ids;
   if(!model){
    model={...chapter,rows:chapter.rows.map((row,k)=>({...row,b:rows[k]}))};
    StudioReview.init(model,review);
   }
   const pos=StudioSelection.resolve(model,root);
   if(!pos)return ids;
   for(let k=pos.k;k<=pos.endK;k++){
    if(!textRows.has(k))continue;
    const from=k===pos.k?pos.start:0,to=k===pos.endK?pos.end:model.rows[k][pos.side].length;
    if(from>=to)continue;
    for(const r of rowRanges(k))if(pos.side===r.side&&from<r.to&&to>r.from)ids.add(r.id);
   }
   return ids;
  }
  function targets(e){
   if(e.kind==='selection')return selectionIds(e);
   if(e.posted!==true||e.editSeq!=null)return [];
   if(e.replyTo!=null){
    const ref=e.replyTo,root=events[ref.seq-1];
    if(!root||root.seq!==ref.seq||root.seq>=e.seq||root.kind!==ref.kind||root.k!==e.k||
       root.replyTo||root.editSeq!=null||!nonempty(root.text))return [];
    if(root.kind==='selection')return e.id==='selection-'+root.seq?selectionIds(root):[];
    if(root.kind!=='comment'||root.posted!==true||root.id!==e.id)return [];
   }
   return result.get(e.id)?.k===e.k?[e.id]:[];
  }
  // An art replacement may answer individual messages posted on its
  // carrier. Never advance the text revision or discard other messages.
  function drawing(fig){
   const tree=fig?.art?.tree;
   if(!list(tree)||tree[0]!=='svg'||!list(tree[3])||!tree[3].length)return null;
   // Object key order and accessibility descriptions aren't drawing changes.
   return JSON.stringify(tree,(_,v)=>list(v)?(['title','desc'].includes(v[0])?null:v):
    v&&typeof v==='object'?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  }
  function replaced(op,fig){
   const match=x=>x?.id===fig.id&&x.k===fig.k;
   const changes=op.changes.filter(match);
   if(changes.length!==1||changes[0].action!=='replace'||!match(changes[0].previous))return false;
   // For a historical operation the next replacement holds its actual
   // result. Comparing only with today's art would validate earlier no-ops.
   const next=events.slice(op.seq).find(e=>!undone.has(e.seq)&&e.kind==='proposal'&&
    e.action==='art-attach'&&e.figureIds?.includes(fig.id));
   const after=next?next.changes?.find(match)?.previous:fig;
   if(!match(after))return false;
   const a=drawing(changes[0].previous),b=drawing(after);
   return a&&b&&a!==b;
  }
  const handled=new Map();
  for(const op of events){
   if(op.kind!=='proposal'||op.action!=='art-attach'||op.operation!=='apply'||undone.has(op.seq)||
      !list(op.handledFeedback)||!list(op.figureIds)||!list(op.changes))continue;
   for(const ref of op.handledFeedback){
    const {figureId:f,suggestionId:id,seq,round}=ref||{};
    const p=sources.get(id),fig=chapter.figures.find(x=>x.id===f);
    if(!fig||!p||p.requiresFigure!==f||blocked.has(f)||!op.figureIds.includes(f)||!replaced(op,fig)||
       !Number.isSafeInteger(seq)||seq<1||seq>=op.seq||result.get(id).round!==round)continue;
    const note=events[seq-1];
    if(note.kind!=='comment'||note.id!==id||note.k!==p.k||note.round!==round||
       intervals.some(x=>x.start<seq&&seq<x.end&&x.ids.includes(f)))continue;
    const vote=events.slice(0,seq-1).findLast(e=>e.kind==='review'&&e.id===f&&e.k===fig.k);
    if(round===1?vote:!(vote?.round===1&&(vote.accept===true||vote.action==='discuss')))continue;
    if(events.slice(seq,op.seq-1).some(e=>!undone.has(e.seq)&&(
       (e.kind==='review'&&(e.id===id||e.id===f))||
       (e.kind==='proposal'&&(e.id===f||e.figureIds?.includes(f)||e.changes?.some(x=>x?.id===f))))))continue;
    handled.set(seq,f);
   }
  }
  for(const e of events){
   if(e.kind==='proposal')continue;
   if(e.kind==='edit'){
    if(!Number.isInteger(e.k))return new Map();
    edit(e);continue
   }
   if(e.kind==='review'){
    const item=result.get(e.id);
    if(!item||item.k!==e.k)continue;
    if(e.round===1&&(e.accept===true||e.action==='discuss'))firstPass.set(e.id,e.seq);
    else firstPass.delete(e.id);
    item.commentSeq=null;
    continue;
   }
   if(!['comment','selection'].includes(e.kind))return new Map();
   if(e.actor?.id==='assistant:codex')continue;
   if(!nonempty(e.text)||!nonempty(e.actor?.id)||(actorId&&e.actor.id!==actorId))continue;
   const round=postedRound(e);
   if(round!==1&&round!==2)continue;
   for(const id of targets(e)){
    const item=result.get(id);
    if(!item||e.seq<=item.revisionSeq||round!==item.round)continue;
    if(round===2&&!firstPass.has(id))continue;
    if(intervals.some(x=>x.start<e.seq&&e.seq<x.end&&x.ids.includes(id)))continue;
    if(handled.has(e.seq)&&id===e.id){
     item.linkedTask=handled.get(e.seq);
     continue;
    }
    item.commentSeq=e.seq;
   }
  }
  for(const id of blocked)result.delete(id);
  // Only an explicit text replacement shares feedback with its figure.
  // Require an eligible target and a comment newer than both revisions
  // and both round transitions. Never propagate by paragraph proximity.
  const direct=new Map([...result].map(([id,x])=>[id,x.commentSeq]));
  function share(from,to){
   const seq=direct.get(from),target=result.get(to);
   if(seq==null||!target||result.get(from).round!==target.round||
      seq<=target.revisionSeq||seq<=(target.commentSeq||0)||
      (target.round===2&&seq<=(firstPass.get(to)??Infinity))||
      intervals.some(x=>x.start<seq&&seq<x.end&&x.ids.includes(to)))return;
   target.commentSeq=seq;
  }
  for(const {id,requiresFigure:f} of chapter.suggestions){
   if(!f||!result.get(f)?.figure)continue;
   share(id,f);share(f,id);
  }
  return result
 }
 return Object.freeze({current,queue:(chapter,state)=>collect(chapter,state)})
})();

;
// Count review IDs, not changed rows, highlights, people or history events.
function chapterCounts(c,state){return chapterWork(c,state).counts}
function chapterWork(c,state){
 const items=new Map(),blocked=new Set(StudioReview.conflicts(c).map(x=>x.id));
 const figures=new Set((c.figures||[]).map(f=>f.id));
 for(const p of StudioReview.pending(c))items.set(p.id,p.round===2?1:0);
 for(const id of figures){
  const status=StudioReview.figureStatus(c,id);
  const stage=status==='discussion'?1:['pending','firstAccepted','accepted'].indexOf(status);
  if(stage>=0&&stage<2)items.set(id,stage);
 }
 const comments=StudioCommentReview.queue(c,state);
 const counts=[0,0],pending=new Map(),feedback=new Set();
 for(const [id,stage] of items)if(!blocked.has(id)){
  const entry=comments.get(id);
  const answered=entry?.round===stage+1&&entry.commentSeq!=null;
  if(answered)feedback.add(id);
  else {counts[stage]++;pending.set(id,stage+1)}
 }
 // Both decisions remain available. Only the current figure carries the
 // shared reminder, and only while both cards would otherwise be pending.
 const linked=new Set();
 for(const [id,round] of pending){
  const figure=comments.get(id)?.linkedTask;
  if(figure&&pending.get(figure)===round){
   pending.delete(id);counts[round-1]--;linked.add(id);
  }
 }
 return {counts,pending,feedback,linked}
}

function mountDirectory(chapters,session){
 const labels=['一轮待审核','二轮待审核'];
 const nav=$('toc'),toggle=$('statsToggle'),compact=matchMedia('(max-width:1151px)');
 const controller=new AbortController(),{signal}=controller;
 const rows=new Map(),table=document.createElement('table');
 table.setAttribute('aria-label','各章审阅进度');
 table.setAttribute('aria-describedby','statsRule');
 table.innerHTML='<thead><tr><th scope="col">章节</th><th scope="col"><select id="reviewRound" aria-label="查看审核轮次"><option value="1">一轮审核</option><option value="2">二轮审核</option></select></th></tr></thead><tbody></tbody>';
 const body=table.tBodies[0];
 const rule=document.createElement('div');
 rule.id='statsRule';
 rule.textContent='数字只统计当前轮次待审核的项目。已反馈需修改的项目不计入。';
 const select=table.querySelector('select'),slot=select.parentElement;
 const phone=matchMedia('(max-width:899px)');
 let round=1;
 function placeSelect(){
  if(phone.matches&&!nav.classList.contains('stats-open'))toggle.after(select);
  else slot.append(select);
 }
 phone.addEventListener('change',placeSelect,{signal});
 select.onkeydown=e=>{
  if(e.altKey||e.ctrlKey||e.metaKey||e.shiftKey)return;
  const next={ArrowUp:'1',ArrowDown:'2',Home:'1',End:'2'}[e.key];
  if(!next)return;
  e.preventDefault();
  if(select.value!==next){select.value=next;select.dispatchEvent(new Event('change',{bubbles:true}))}
 };
 select.onchange=()=>{
  round=Number(select.value);
  display();
  detailPanel.changeReviewRound();
 };
 function put(tr,values){
  const cell=tr.cells[1],value=values?.[round-1];
  const text=values?(value?String(value):''):'—';
  cell.setAttribute('aria-label',labels[round-1]+(values?' '+value:'读取中'));
  if(cell.textContent===text)return;
  if(!text){cell.replaceChildren();return}
  const count=document.createElement('span');
  count.className=value?'todo-count':'todo-empty';
  count.textContent=text;cell.replaceChildren(count);
 }
 function display(){
  table.dataset.round=select.dataset.round=String(round);
  let failed=0,loaded=0;
  for(const [c,item] of rows){
   const {tr,button,error}=item,counts=error?null:item.counts;
   put(tr,counts);
   if(counts)loaded++;else if(error)failed++;
   const summary=counts?labels[round-1]+' '+counts[round-1]:error?'读取失败，将自动重试':'读取中';
   const label='第 '+c.id+' 章 '+c.title+'，'+summary;
   if(button.title!==label){
    button.querySelector('.toc-name').textContent=c.title;
    button.title=label;
    button.setAttribute('aria-label',label);
   }
  }
  const message=failed?failed+' 章读取失败，自动重试中':loaded<rows.size?'正在读取 '+loaded+' / '+rows.size+' 章':'';
  if($('statsStatus').textContent!==message)$('statsStatus').textContent=message;
  toggle.title=message||'查看全书审阅统计';
 }
 function expand(open){
  nav.classList.toggle('stats-open',open);
  placeSelect();
  toggle.setAttribute('aria-expanded',String(open));
  toggle.textContent=open?'收起':'统计';
  if(open)nav.querySelector('[aria-current]')?.focus({preventScroll:true});
  revealChapter(nav.querySelector('[aria-current]'))
 }
 toggle.onclick=()=>expand(!nav.classList.contains('stats-open'));
 document.addEventListener('pointerdown',e=>{
  if(nav.classList.contains('stats-open')&&!nav.contains(e.target)&&!toggle.contains(e.target))expand(false)
 },{signal});
 nav.addEventListener('keydown',e=>{
  if(e.key==='Escape'&&nav.classList.contains('stats-open')){
   e.preventDefault();expand(false);toggle.focus()
  }
 },{signal});
 nav.addEventListener('focusout',e=>{
  if(e.relatedTarget&&!nav.contains(e.relatedTarget)&&e.relatedTarget!==toggle&&nav.classList.contains('stats-open'))expand(false)
 },{signal});
 compact.addEventListener('change',()=>expand(false),{signal});
 for(const c of chapters){
  const tr=body.insertRow(),button=chapterButton(c);
  tr.innerHTML='<th scope="row"></th><td></td>';
  button.querySelector('em').remove();
  tr.cells[0].append(button);
  tr.onclick=e=>{
   if(!button.contains(e.target)){button.click();return}
   if(nav.classList.contains('stats-open'))expand(false)
  };
  rows.set(c,{tr,button})
 }
 nav.replaceChildren(table,rule);placeSelect();
 $('chapterCount').textContent=chapters.length+' 章';
 display();
 let current=null,timer,paused=false,epoch=0;
 function selectChapter(c){
  if(c===current)return;
  current=c;
  for(const [chapter,{button}] of rows){
   if(chapter===c)button.setAttribute('aria-current','true');
   else button.removeAttribute('aria-current');
   button.tabIndex=chapter===c?0:-1;
  }
  revealChapter(rows.get(c)?.button)
 }
 // The live editor owns its own review model. Never install a background
 // response into that editor, change its base version or touch its drafts.
 function receive(c,state,installed=false){
  const item=rows.get(c);
  if(!item||signal.aborted)return;
  if(!state){item.error=true;display();return}
  if(state.version<item.version)return;
  if(state.unchanged){
   if(item.counts&&state.version===item.version&&item.error){item.error=false;display()}
   return
  }
  let model=c;
  if(!installed){
   if(!Number.isSafeInteger(state.version)||state.version<0||state.review?.version!==1||
      !Array.isArray(state.rows)||state.rows.length!==c.rows.length||
      !state.rows.every(s=>typeof s==='string'))throw Error('章节统计不可用');
   model={...c,rows:c.rows.map((row,k)=>({...row,b:state.rows[k]}))};
   StudioReview.init(model,state.review)
  }
  item.version=state.version;
  item.work=chapterWork(model,state);
  item.counts=item.work.counts;
  item.error=false;
  // A focused editor can delay installation. Refresh only the markers,
  // without replacing the focused card, its input or the chapter model.
  if(current===c&&!installed)paintReviewWork(c,document.querySelector('#detailPanel .md-top h2'),$('detailToggle'));
  display()
 }
 async function refresh(c){
  const item=rows.get(c),base=item.version,started=epoch;
  try{
   const state=await session.request('/api/chapters/'+c.id+(base==null?'':'?since='+base),{signal});
   if(signal.aborted||current===c||item.version!==base||epoch!==started)return;
   receive(c,state)
  }catch{
   if(current!==c&&item.version===base&&epoch===started)receive(c,null)
  }
 }
 // At most two concurrent reads. After initial load, rotate through pairs
 // using the revision endpoint. Pause when hidden and back off on errors.
 let cursor=0;
 async function cycle(initial=false){
  if(signal.aborted)return;
  if(!document.hidden&&!paused){
   const others=chapters.filter(c=>c!==current);
   const batch=initial?others:others.concat(others).slice(cursor,cursor+Math.min(2,others.length));
   for(let i=0;i<batch.length&&!signal.aborted&&!document.hidden&&!paused;i+=2){
    await Promise.all(batch.slice(i,i+2).filter(c=>c!==current).map(refresh))
   }
   cursor=(cursor+batch.length)%Math.max(others.length,1)
  }
  if(!signal.aborted)timer=setTimeout(cycle,[...rows.values()].some(r=>r.error)?6000:3000)
 }
 return {selectChapter,receive,round:()=>round,work:c=>rows.get(c)?.work,start:()=>cycle(true),
  pause(value){paused=value;epoch++},version:c=>rows.get(c)?.version??0,
  dispose(){clearTimeout(timer);controller.abort();select.remove()}}
}

;
'use strict';
const $=id=>document.getElementById(id), $$=s=>[...document.querySelectorAll(s)];
/* Lucide and Feather paths on a 24px grid. License notices in styles.css. */
const paths={
 type:'M4 7V5h16v2M12 5v14M9 19h6',
 copy:'M9 10a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v10a2 2 0 0 1-2 2h-9a2 2 0 0 1-2-2ZM5 16H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h10a2 2 0 0 1 2 2v1',
 refresh:'M3 12a9 9 0 0 1 9-9c2.5 0 4.9 1 6.7 2.8L21 8M21 3v5h-5m5 4a9 9 0 0 1-9 9 9.5 9.5 0 0 1-6.7-2.8L3 16m5 0H3v5',
 files:'M15 2H9a2 2 0 0 0-2 2v12a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V8Zm0 0v6h6M3 8v12a2 2 0 0 0 2 2h10',
 review:'M20 3H4a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2V5a2 2 0 0 0-2-2ZM15 3v18',
 check:'M20 6 9 17l-5-5',
 undo:'M9 4L3 10l6 6M4 10h10a6 6 0 0 1 6 6v3',
 books:'M4 4v16m4-16v16m4-16v16m3-16 5 15',
 sidebar:'M4 3.5h16a1.5 1.5 0 0 1 1.5 1.5v14a1.5 1.5 0 0 1-1.5 1.5H4A1.5 1.5 0 0 1 2.5 19V5A1.5 1.5 0 0 1 4 3.5ZM9 4v16',
 columns:'M3 4h18v16H3zM12 4v16',diff:'M3 6h8m3 0h7m-4-3v6M3 12h9m-9 6h7m4 0h7',
 x:'M18 6 6 18M6 6l12 12',prev:'m15 18-6-6 6-6',next:'m9 18 6-6-6-6',down:'m6 9 6 6 6-6',
 folder:'M2 7V5a1 1 0 0 1 1-1h6l2 2h10a1 1 0 0 1 1 1v12a1 1 0 0 1-1 1H3a1 1 0 0 1-1-1V7ZM2 9h20',
 file:'M5 2h9l5 5v15H5zM14 2v6h5M9 12h6M9 16h6',
 search:'M19 11a8 8 0 1 1-16 0 8 8 0 1 1 16 0ZM21 21l-4.35-4.35',
 expand:'M3 9V4h5m8 0h5v5m0 6v5h-5M8 20H3v-5',shrink:'M8 4v5H3m18 0h-5V4m0 16v-5h5M3 15h5v5',
 download:'M12 3v12m-5-5 5 5 5-5M3 15v5h18v-5',
 book:'M12 6q-4-3-10-1v14q6-2 10 1 4-3 10-1V5q-6-2-10 1v14',
 lock:'M5 10h14v11H5zM8 10V7a4 4 0 0 1 8 0v3',
 pen:'M4 20l1-5L17 3q1-1 2 0l2 2q1 1 0 2L9 19zM15 5l4 4M14 20h7',
 link:'M10 13a4.5 4.5 0 0 0 6.6.3l3.5-3.5a4.5 4.5 0 0 0-6.4-6.4l-2 2M14 11a4.5 4.5 0 0 0-6.6-.3l-3.5 3.5a4.5 4.5 0 0 0 6.4 6.4l2-2',
 unlink:'M14 8l3-3a3 3 0 0 1 4 4l-3 3M10 16l-3 3a3 3 0 0 1-4-4l3-3M3 3l18 18',
 checkCircle:'M22 12a10 10 0 1 1-20 0 10 10 0 0 1 20 0ZM7.5 12l3 3 6-6',minus:'M5 12h14',plus:'M5 12h14M12 5v14'
};
const svg=n=>'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="'+paths[n]+'"/></svg>';
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
$$('[data-ico]').forEach(e=>e.innerHTML=svg(e.dataset.ico));
const l=$('left'),r=$('right'),mobile=matchMedia('(max-width:680px)');
let book=[],ch,token,folder,changes=false,sync=true,reading=l,prefs={size:18,font:'serif',space:2},positions={},timer;
prefs.highlight=true;
const changed=(x,k,c=ch)=>x.a!==x.b||x.pa!==x.pb||StudioReview.pending(c).some(item=>item.k===k);
function visibleFigures(c){
 return (c.figures||[]).filter(fig=>!['rejected','inactive'].includes(StudioReview.figureStatus(c,fig.id)))
}
function inFilter(x,k,c=ch){
 return StudioReview.joins(c).some(p=>p.joinNext===k)||changed(x,k,c)||visibleFigures(c).some(fig=>{
  const range=StaticArt.range(fig);
  return fig.k===k||(range&&range.start-1<=k&&k<=range.end)
 })
}
function count(c){
 const affected=new Set(StudioReview.pending(c).map(item=>item.k));
 for(const fig of visibleFigures(c))affected.add(fig.k);
 c.rows.forEach((x,k)=>{if(x.a!==x.b||x.pa!==x.pb)affected.add(k)});
 return affected.size
}
const pad=n=>(''+n).padStart(2,'0');
function toast(s){$('toast').textContent=s;$('toast').hidden=false;clearTimeout(timer);timer=setTimeout(()=>$('toast').hidden=true,3200)}
const chapterNav=$('toc');
let navBook,navCurrent;
// Scroll only the chapter strip. The editor and the review list keep their
// own scroll positions, including when the strip changes orientation.
function revealChapter(button){
 if(!button)return;
 const bounds=chapterNav.getBoundingClientRect(),item=button.closest('tr').getBoundingClientRect();
 const clip={left:bounds.left,right:bounds.right,top:bounds.top+chapterNav.querySelector('thead').offsetHeight,
  bottom:bounds.bottom};
 if(item.top<clip.top)chapterNav.scrollTop+=item.top-clip.top-4;
 else if(item.bottom>clip.bottom)chapterNav.scrollTop+=item.bottom-clip.bottom+4;
 if(item.left<clip.left)chapterNav.scrollLeft+=item.left-clip.left-4;
 else if(item.right>clip.right)chapterNav.scrollLeft+=item.right-clip.right+4;
}
function chapterButton(c){
 const button=document.createElement('button');
 button.type='button';button.dataset.chapter=c.id;button.dataset.slot='sidebar-menu-button';
 button.setAttribute('aria-controls','panes');
 button.innerHTML='<small></small><span class="toc-name"></span><em data-slot="sidebar-menu-badge" aria-hidden="true"></em>';
 button.firstElementChild.textContent=c.id;
 button.querySelector('.toc-name').textContent=c.title;
 button.onclick=async event=>{
  if(c===ch)return;
  const keyboard=event.detail===0;
  const opened=await select(c);
  if(opened&&keyboard&&document.activeElement===document.body&&c===ch){
   button.focus({preventScroll:true});
  }
 };
 return button;
}
function toc(){directory?.selectChapter(ch)}
// Moving focus never loads a chapter. Enter / Space use the same activation
// path as a click, including draft protection and authenticated sync.
chapterNav.addEventListener('keydown',event=>{
 if(event.altKey||event.ctrlKey||event.metaKey||event.shiftKey||event.isComposing)return;
 const items=[...chapterNav.querySelectorAll('button[data-chapter]')],at=items.indexOf(event.target);
 if(at<0)return;
 const index={ArrowLeft:at-1,ArrowUp:at-1,ArrowRight:at+1,ArrowDown:at+1,Home:0,End:items.length-1}[event.key];
 if(!Number.isInteger(index))return;
 event.preventDefault();
 const next=items[Math.max(0,Math.min(items.length-1,index))];
 next.focus({preventScroll:true});revealChapter(next);
});
window.addEventListener('resize',()=>revealChapter(chapterNav.contains(document.activeElement)?
 document.activeElement:chapterNav.querySelector('[aria-current]')));
function updateStats(){
 const total=count(ch),pending=StudioReview.pending(ch).length;
 $('copyChapter').title=pending?'仅复制已确认的正文，不含待审建议、插图和留言':'复制本章已确认的正文，不含插图和留言';

 if($('badge').textContent!==String(total))toc();
 $('badge').textContent=total;
 $('status').innerHTML=total?svg('diff')+'涉及 '+total+' 段':svg('checkCircle')+'两稿一致';
 // Row IDs stay aligned with the source. Count each hard break in the
 // draft as a new paragraph, even while the user is on an empty last line.
 const paragraphs=ch.rows.reduce((total,row,k)=>k&&row.j!==null?
  total+row.b.split(/\r\n?|[\n\u2028\u2029]/u).length:total,0);
 $('paragraphCount').textContent='修改稿 '+(paragraphs-StudioReview.joins(ch).length)+' 段';
 for(const [id,key] of [['leftCount','a'],['rightCount','b']]){
  $(id).textContent=ch.rows.reduce((s,row)=>s+[...row[key].replace(/\s/g,'')].length,0).toLocaleString('en-US')+' 字'
 }
 remote.status()
}
// Analyze raw text once per changed row. The reader uses sentence ranges,
// while the panel groups the edits into short, navigable descriptions.
let analyses=[],selectionPanel;
const detailPanel=StudioDetails.mount({
 host:$('detailPanel'),toggle:$('detailToggle'),locate:locateEdit,onResize:align,
 onDecide:decideReview,onDecideFigure:decideFigure,locateFigure,
 onUpdate:()=>selectionPanel?.update(),
 ...collaborationCards
});
selectionPanel=StudioSelection.mount({
 chapter:()=>ch,onCards:detailPanel.setSelections,
 events:()=>ch?remote.events:[],submit:submitAnnotation,dock:reviewComposer,
 showPanel:detailPanel.showSelection,
 showSide:side=>{
  if(changes)filter(false);
  if(innerWidth<955)detailPanel.setOpen(false);
  showSide(side==='b');reading=side==='b'?r:l
 }
});
function analyzeLine(c,k){return paragraphMarks(c.rows[k],StudioSentences.forRow(c,k,detailPanel.colorContext(c,k)))}
function rowStage(analysis){
 const stages=new Set(analysis.right.map(m=>m.stage));
 return stages.has('pending')?'pending':stages.has('first')?'first':stages.has('second')?'second':'';
}
function locateEdit(k,fromB=0,fromA=fromB,id){
 if(changes&&!r.querySelector('[data-row="'+k+'"]'))filter(false);
 showSide(true);
 reading=r;
 for(const pane of [r,l]){
  const row=pane.querySelector('[data-row="'+k+'"]');
  if(!row)continue;
  StaticArt.reveal(row);
  const at=pane===r?fromB:fromA;
  const marks=[...row.querySelectorAll('.le-mirror [data-from]')].filter(mark=>
   id?mark.dataset.reviewId===id:!mark.dataset.reviewId);
  const target=marks.find(m=>+m.dataset.from===at)||
    marks.find(m=>+m.dataset.from<at&&+m.dataset.to>at)||marks[0]||row;
  pane.querySelectorAll('.located').forEach(el=>el.classList.remove('located'));
  target.classList.add('located');
  setTimeout(()=>target.classList.remove('located'),2200);
  if(pane===l&&(mobile.matches||sync))continue;
  pane.scrollTop+=target.getBoundingClientRect().top-pane.getBoundingClientRect().top-pane.clientHeight*.25
 }
 if(sync&&!mobile.matches)l.scrollTop=r.scrollTop;
 progress()
}
// Offsets are measured against the unformatted text; numbering and indent
// belong to the reader only and never enter the draft.
function lineOptions(x,k,right,analysis){
 const name=k?'第 '+pad(k)+' 段':'章节标题';
 const ranges=right?analysis.right:analysis.left;
 return {text:right?x.b:x.a,ranges,k,prefix:right?x.pb:x.pa,editable:right&&x.j!==null,label:'编辑修改稿'+name}
}
function renderLine(x,k,right,diff){
 const number=k?'<span class="num">'+pad(k)+'</span>':'';
 const opts=lineOptions(x,k,right,diff),prefix=opts.prefix;
 const name=k?'第 '+pad(k)+' 段':'章节标题',tag=k?'p':'h2';
 const pending=StudioReview.pending(ch).some(item=>item.k===k);
 const reset='';
 return '<article data-row="'+k+'" data-stage="'+rowStage(diff)+'" class="row'+(changed(x,k)?' changed':'')+(pending?' pending':'')+'">'+number+
   '<'+tag+' class="line">'+(prefix?'<span class="prefix">'+esc(prefix)+'</span>':'')+
   StudioLines.html(opts)+'</'+tag+'>'+reset+'</article>'
}
// Keep diagrams entirely outside the editable passage and chapter data.
// Their height is included in the same row pairing used for text changes.
function figureSlot(id){
 return [...r.querySelectorAll('.figure-slot')].find(el=>el.dataset.figureId===id)
}
function setFigureStatus(slot,fig){
 const status=StudioReview.figureStatus(ch,fig.id);
 const label=status==='discussion'?'待讨论 · 待二审':status==='accepted'?'二审已确认':status==='firstAccepted'?'待二审':'待一审';
 slot.dataset.status=status;
 slot.querySelector('.figure-status').textContent='插图 · '+label;
 slot.setAttribute('aria-label','审阅插图《'+fig.title+'》，'+label);
}
function insertFigure(fig){
 const row=r.querySelector('[data-row="'+fig.k+'"]');
 if(!row)return;
 const slot=document.createElement('div'),label=document.createElement('div');
 slot.className='figure-slot';slot.dataset.figureId=fig.id;
 const image=StudioFigures.render(fig);
 image.tabIndex=0;image.setAttribute('role','button');
 image.setAttribute('aria-label','审阅插图《'+fig.title+'》');
 const controls=document.createElement('div');
 controls.className='figure-controls';
 label.className='figure-status';controls.append(label);
 slot.append(controls,image);
 setFigureStatus(slot,fig);
 image.setAttribute('aria-label','定位插图《'+fig.title+'》的审阅卡并显示评论按钮');
 image.setAttribute('aria-pressed','false');
 image.onclick=e=>{
  const selection=document.getSelection();
  if(e.detail&&selection?.isCollapsed===false){
   // Rapid taps can select a label inside the newly tapped figure.
   if(e.detail<2||!image.contains(selection.anchorNode)||!image.contains(selection.focusNode))return;
   selection.removeAllRanges();
  }
  if(selectionPanel.hasDraft()){image.focus({preventScroll:true});reviewComposer.busy();return}
  if(!detailPanel.selectFigure(fig.k,fig.id))return;
  // Opening the mobile panel shrinks the reading pane. Keep the image
  // visible before positioning the separate comment button.
  const box=image.getBoundingClientRect(),pane=r.getBoundingClientRect();
  if(box.top>pane.bottom-44||box.bottom<pane.top+44)
   r.scrollTop+=box.top-pane.top-Math.max(0,(pane.height-box.height)/2);
  selectionPanel.pickFigure(fig,e.detail===0)
 };
 image.onkeydown=e=>{
  if((e.key==='Enter'||e.key===' ')&&!e.repeat){e.preventDefault();image.click()}
 };
 StaticArt.place(row,slot,fig,ch)
}
function locateFigure(k,id){
 const slot=figureSlot(id);
 if(!slot){locateEdit(k,0,0,id);return}
 showSide(true);reading=r;
 r.querySelectorAll('.located').forEach(el=>el.classList.remove('located'));
 slot.classList.add('located');
 setTimeout(()=>slot.classList.remove('located'),2200);
 r.scrollTop+=slot.getBoundingClientRect().top-r.getBoundingClientRect().top-
  Math.max(12,(r.clientHeight-slot.offsetHeight)/2);
 if(sync&&!mobile.matches)l.scrollTop=r.scrollTop;
 progress()
}
function canSwitchChapter(c){
 if(c!==ch&&selectionPanel?.hasDraft?.()){
  toast('新评论尚未提交，请先提交或取消。');
  selectionPanel.focusDraft();
  return false
 }
 return true
}
function drawChapter(c,pos){
 if(ch)positions[ch.id+changes]=[l.scrollTop,r.scrollTop];
 ch=c;toc();
 const idx=book.indexOf(c);
 $('crumb').innerHTML='<span>第 '+c.id+' 章</span>'+svg('next')+'<b>'+esc(c.title)+'</b>';
 document.title=c.title+' · 书稿协作';
 $('prev').disabled=idx===0;$('next').disabled=idx===book.length-1;
 $('all').setAttribute('aria-pressed',!changes);$('changes').setAttribute('aria-pressed',changes);
 updateStats();
 const html=['',''];
 analyses=c.rows.map((x,k)=>analyzeLine(c,k));
 c.rows.forEach((x,k)=>{
  if(changes&&!inFilter(x,k))return;
  html[0]+=renderLine(x,k,false,analyses[k]);html[1]+=renderLine(x,k,true,analyses[k]);
 });
 l.innerHTML=html[0];r.innerHTML=html[1];$('empty').hidden=Boolean(html[0]);
 for(const fig of visibleFigures(c))insertFigure(fig);joinRecords(c);for(const fig of visibleFigures(c))StaticArt.foldRows(c,fig);
 detailPanel.update(c,analyses);
 const p=pos||positions[c.id+changes]||[0,0];
 align();l.scrollTop=p[0];r.scrollTop=p[1];progress();
}
function sizePair(left,right){
 left.style.minHeight=right.style.minHeight='';
 if(right.closest('.joined-records,.figure-records')){align();return}
 if(!mobile.matches&&sync){
  const h=Math.ceil(Math.max(left.getBoundingClientRect().height,right.getBoundingClientRect().height));
  left.style.minHeight=right.style.minHeight=h+'px';
  l.scrollTop=r.scrollTop
 }
}
// Batch typing on one paragraph, separating distinct visits and pauses.
let activeEdit;
function batchId(k){
 const now=Date.now();
 if(!activeEdit||activeEdit.chapter!==ch||activeEdit.k!==k||now-activeEdit.at>=1200){
  const id=Array.from(crypto.getRandomValues(new Uint8Array(16)),n=>n.toString(16).padStart(2,'0')).join('');
  activeEdit={chapter:ch,k,id};
 }
 activeEdit.at=now;
 return activeEdit.id
}
r.addEventListener('focusout',e=>{if(e.target.classList.contains('le-input'))activeEdit=null});
function editLine(passage,value,composing=false){
 const row=passage.closest('.row'),k=Number(row.dataset.row);
 if(!ch.rows[k]||!r.contains(passage))return;
 reading=r;
 if(composing){sizePair(l.querySelector('[data-row="'+k+'"]'),row);return}
 const before=ch.rows[k].b;
 if(StudioReview.edit(ch,k,value)){
  detailPanel.trackInput?.(ch,k,before);
  remote.edit(k,value,batchId(k));
 }
 refreshLine(k)
}
// A decision may change just the round, just the colour, or the text.
// Repaint the two mirrors in place so the native edit control survives.
function refreshLine(k){

 const x=ch.rows[k],selector='[data-row="'+k+'"]';
 const row=r.querySelector(selector),old=l.querySelector(selector);
 analyses[k]=analyzeLine(ch,k);
 updateStats();
 if(!row||!old){detailPanel.update(ch,analyses,k);return}
 const passage=row.querySelector('.passage');
 StudioLines.paint(old.querySelector('.passage'),lineOptions(x,k,false,analyses[k]));
 StudioLines.paint(passage,lineOptions(x,k,true,analyses[k]));
 detailPanel.update(ch,analyses,k);
 const pending=StudioReview.pending(ch).some(item=>item.k===k);
 for(const el of [old,row]){
  el.classList.toggle('changed',changed(x,k));
  el.dataset.stage=rowStage(analyses[k]);
  el.classList.toggle('pending',pending)
 }
 sizePair(old,row);progress();
 if(changes&&!row.contains(document.activeElement))blurLine(passage)
}
function blurLine(passage){
 if(!changes||!r.contains(passage))return;
 const row=passage.closest('.row'),k=Number(row.dataset.row);
 if(!inFilter(ch.rows[k],k))requestAnimationFrame(()=>{
  if(!r.contains(row)||!changes||row.contains(document.activeElement)||inFilter(ch.rows[k],k))return;
  l.querySelector('[data-row="'+k+'"]')?.remove();row.remove();
  $('empty').hidden=!!r.children.length;progress()
 })
}
StudioLines.mount(r,{onInput:editLine,onBlur:blurLine});
r.addEventListener('focusin',e=>{if(e.target.tagName==='TEXTAREA')reading=r});
function align(){
 if(!ch)return;
 const a=[...l.children],b=[...r.children];
 for(const e of [...a,...b])e.style.minHeight='';
 if(!mobile.matches&&sync){
  const h=a.map((e,i)=>Math.ceil(Math.max(e.getBoundingClientRect().height,b[i].getBoundingClientRect().height)));
  a.forEach((e,i)=>e.style.minHeight=b[i].style.minHeight=h[i]+'px');
  (reading===l?r:l).scrollTop=reading.scrollTop;
 }
 progress()
}
function progress(){
 const e=reading,n=e.scrollHeight-e.clientHeight;
 const pct=n>0?Math.min(100,Math.round(100*e.scrollTop/n)):0;
 $('percent').textContent=pct+'%';$('track').firstChild.style.width=pct+'%'
}
// Opening the rail reflows both readers. Keep the clicked character on screen,
// including a click several wrapped lines into one long highlighted sentence.
function readingAnchor(mark,x,y){
 const text=mark?.firstChild;
 if(!text?.length||!document.createRange||mark.getClientRects().length<2)return mark;
 const range=document.createRange();
 if(!range.getBoundingClientRect)return mark;
 let left=0,right=text.length-1;
 while(left<right){
  const mid=(left+right)>>1;
  range.setStart(text,mid);range.setEnd(text,mid+1);
  const rect=range.getBoundingClientRect();
  if(rect.bottom<y||(rect.top<=y&&rect.right<x))left=mid+1;
  else right=mid
 }
 range.setStart(text,left);range.setEnd(text,left+1);
 return range
}
function revealEdit(event){
 if(event.button>0||event.detail>1||event.defaultPrevented||event.shiftKey||event.metaKey||
    event.ctrlKey||event.altKey||event.isComposing||event.target.closest('button,.figure-slot'))return;
 if(selectionPanel?.selecting())return;
 const field=event.target.closest('.le-input');
 if(field?field.selectionStart!==field.selectionEnd:document.getSelection()?.isCollapsed===false)return;
 const note=StudioLines.noteHit(event),edits=prefs.highlight?StudioLines.hit(event)||[]:[];
 if(!note&&!edits.length){detailPanel.clearFilter();return}
 const pane=event.currentTarget,element=(note||edits[0]).element;
 const anchor=$('detailPanel').hidden?readingAnchor(element,event.clientX,event.clientY):null;
 const before=anchor?.getBoundingClientRect().top;
 detailPanel.selectBody(edits,note?.keys,pane===r?'b':'a');
 if(!anchor)return;
 const top=pane.getBoundingClientRect().top;
 const desired=Math.max(top,Math.min(before,top+pane.clientHeight-2*prefs.size));
 pane.scrollTop+=anchor.getBoundingClientRect().top-desired;
 if(sync&&!mobile.matches)(pane===l?r:l).scrollTop=pane.scrollTop;
 progress()
}
for(const pane of [l,r]){
 const other=pane===l?r:l;
 pane.addEventListener('click',revealEdit);
 for(const ev of ['wheel','touchstart','pointerdown','focus','keydown'])pane.addEventListener(ev,()=>{reading=pane},{passive:true});
 pane.onscroll=()=>{if(reading!==pane)return;if(sync&&!mobile.matches&&other.scrollTop!==pane.scrollTop)other.scrollTop=pane.scrollTop;progress()};
 pane.onpointerover=e=>{if(e.pointerType==='touch')return;const a=e.target.closest('.row');$$('.hover').forEach(x=>x.classList.remove('hover'));if(a)$$('[data-row="'+a.dataset.row+'"]').forEach(x=>x.classList.add('hover'))};
 pane.onpointerleave=()=>$$('.hover').forEach(x=>x.classList.remove('hover'));
}
$('sync').onclick=()=>{sync=!sync;$('sync').setAttribute('aria-pressed',sync);$('sync').innerHTML=svg(sync?'link':'unlink');$('sync').title=sync?'已同步滚动，点击解除':'开启同步滚动';align()};
function showSide(right){
 if(!mobile.matches)return;
 const old=reading,top=old.scrollTop,idx=[...old.children].findIndex(e=>e.getBoundingClientRect().bottom>old.getBoundingClientRect().top);
 document.body.classList.toggle('show-right',right);
 $('leftName').classList.toggle('active',!right);$('rightName').classList.toggle('active',right);
 reading=right?r:l;
 if(sync&&old!==reading)reading.scrollTop=idx>0?reading.children[idx].offsetTop:top;
 progress()
}
$('leftName').onclick=()=>showSide(false);$('rightName').onclick=()=>showSide(true);
// Use the chapter model, including rows hidden by the differences filter.
// A live IME edit can still be ahead of the last committed input event.
function chapterText(c){
 const input=document.activeElement, live=r.contains(input)&&input.tagName==='TEXTAREA';
 const index=live?Number(input.closest('.row').dataset.row):-1;
 const approved=StudioReview.confirmed(c),pending=StudioReview.pending(c),joined=new Set(StudioReview.joins(c,true).map(p=>p.joinNext));
 const lines=[];
 // Do not copy visual paragraph indents.
 const bodyStart=/^[\s\u200B\u2060\uFEFF]+/u;
 c.rows.forEach((row,k)=>{
  if(k===0||row.j===null)return; // The title is a separate row, even if edited.
  const value=k===index&&!pending.some(item=>item.k===k)?StudioLines.value(input.closest('.passage')):approved[k];
  let prefix=row.pb,continuation=joined.has(k);
  for(const line of StudioReview.plainText(c,k,value).split(/\r\n?|[\n\u2028\u2029]/u)){
   const text=line.replace(bodyStart,'');
   if(!text)continue;
   // Spacing after a list marker is internal, not a paragraph indent.
   if(continuation&&lines.length)lines[lines.length-1]+=text;
   else lines.push(prefix?prefix+line:text);
   continuation=false;
   prefix='';
  }
 });
 return lines.join('\n')
}
function copyLocalText(value){
 if(typeof document.execCommand!=='function')return false;
 const focused=document.activeElement,field=document.createElement('textarea');
 const selection=focused?.tagName==='TEXTAREA'?[focused.selectionStart,focused.selectionEnd,focused.selectionDirection]:null;
 const pos=[l.scrollTop,r.scrollTop],prior=reading;
 field.className='copy-buffer';field.value=value;field.readOnly=true;field.tabIndex=-1;
 // Force the legacy copy path to publish just text, never editor styles.
 function plainCopy(event){
  if(!event.clipboardData)return;
  event.clipboardData.clearData();
  event.clipboardData.setData('text/plain',value);
  event.preventDefault()
 }
 document.body.append(field);
 document.addEventListener('copy',plainCopy,true);
 try{
  field.focus({preventScroll:true});field.select();field.setSelectionRange(0,value.length);
  return document.execCommand('copy')===true
 }catch{return false}
 finally{
  document.removeEventListener('copy',plainCopy,true);
  field.remove();
  if(focused?.isConnected){
   focused.focus({preventScroll:true});
   if(selection)focused.setSelectionRange(...selection)
  }
  reading=prior;l.scrollTop=pos[0];r.scrollTop=pos[1]
 }
}
function keepEditorFocus(e){
 if(e.button===0&&r.contains(document.activeElement))e.preventDefault()
}
$('copyChapter').addEventListener('pointerdown',keepEditorFocus);
$('copyChapter').addEventListener('mousedown',keepEditorFocus);
$('copyChapter').onclick=async()=>{
 const current=ch,text=chapterText(current);
 if(!text)return toast('本章没有可复制的正文。');
 let copied=false;
 try{
  if(navigator.clipboard?.writeText){
   await navigator.clipboard.writeText(text);
   copied=true
  }
 }catch{}
 if(!copied)copied=copyLocalText(text);
 toast(copied?'已复制第 '+current.id+' 章正文'+(StudioReview.pending(current).length?'，未含待审建议':''):'复制失败，请检查浏览器的剪贴板权限。')
};

function filter(value){if(!ch)return;if(changes===value)return;const p=positions[ch.id+value]||[0,0];positions[ch.id+changes]=[l.scrollTop,r.scrollTop];changes=value;select(ch,p)}
$('all').onclick=$('backAll').onclick=()=>filter(false);$('changes').onclick=()=>filter(true);
$('prev').onclick=()=>select(book[book.indexOf(ch)-1]);$('next').onclick=()=>select(book[book.indexOf(ch)+1]);
function focusMode(v){document.body.classList.toggle('focus-mode',v);$('focus').innerHTML=svg(v?'shrink':'expand');$('focus').setAttribute('aria-pressed',String(v));$('focus').title=v?'退出专注阅读':'专注阅读';align()}
$('focus').onclick=()=>focusMode(!document.body.classList.contains('focus-mode'));
function menus(keep){
 const open=keep==='type'&&$('typeMenu').hidden;
 $('typeMenu').hidden=!open;
 $('type').setAttribute('aria-expanded',open)
}
document.addEventListener('click',e=>{
 if(e.target.closest('#type'))menus('type');
 else if(!e.target.closest('#typeMenu'))menus()
});
function applyPrefs(){
 const s=document.documentElement.style;
 s.setProperty('--reading','var(--'+prefs.font+')');s.setProperty('--size',prefs.size+'px');s.setProperty('--space',prefs.space);
 $('fontSize').textContent=prefs.size+' px';$('smaller').disabled=prefs.size<=15;$('bigger').disabled=prefs.size>=27;
 $$('[data-font]').forEach(e=>e.setAttribute('aria-pressed',e.dataset.font===prefs.font));
 $$('[data-space]').forEach(e=>e.setAttribute('aria-pressed',+e.dataset.space===prefs.space));
 $('numbers').checked=prefs.numbers!==false;$('highlight').checked=prefs.highlight!==false;
 document.body.classList.toggle('no-num',!$('numbers').checked);document.body.classList.toggle('no-mark',!$('highlight').checked);
 align()
}
$$('[data-font]').forEach(e=>e.onclick=()=>{prefs.font=e.dataset.font;applyPrefs()});
$$('[data-space]').forEach(e=>e.onclick=()=>{prefs.space=+e.dataset.space;applyPrefs()});
for(const id of ['numbers','highlight'])$(id).onchange=()=>{prefs[id]=$(id).checked;applyPrefs()};
$('smaller').onclick=()=>{prefs.size--;applyPrefs()};$('bigger').onclick=()=>{prefs.size++;applyPrefs()};
const dialog=$('dialog');
function modal(title,html){
 $('dialogContent').innerHTML='<div class="dialog-head"><h2 id="dialogTitle">'+esc(title)+'</h2><span class="spacer"></span><button aria-label="关闭" class="icon" id="close">'+svg('x')+'</button></div><div class="dialog-body">'+html+'</div>';
 dialog.setAttribute('aria-labelledby','dialogTitle');
 $('close').onclick=()=>dialog.close();dialog.showModal();
}
dialog.onclick=e=>{if(e.target===dialog&&!updatingLayout)dialog.close()};
dialog.addEventListener('cancel',e=>{if(updatingLayout)e.preventDefault()});
let updatingLayout=false;
function search(){
 modal('搜索全书','<input data-slot="input" id="query" placeholder="输入字词或章节名" type="search" autocomplete="off" aria-label="搜索全书"><div id="searchSummary"></div><div id="results"></div>');
 const field=$('query');field.focus();
 field.oninput=()=>{
  const q=field.value.trim(),out=$('results');out.replaceChildren();$('searchSummary').textContent='';if(!q)return;
  let n=0;
  for(const c of book)c.rows.forEach((x,i)=>{
   const s=x.a.includes(q)?x.a:x.b,at=s.indexOf(q);if(at<0)return;
   n++;
   const e=document.createElement('button');e.innerHTML='<span>'+c.id+'　'+esc(c.title)+(i?'　段落 '+pad(i):'')+'</span>'+(at>26?'…':'')+esc(s.slice(Math.max(0,at-26),at))+'<mark>'+esc(q)+'</mark>'+esc(s.slice(at+q.length,at+q.length+36))+(at+q.length+36<s.length?'…':'');
   e.onclick=async()=>{dialog.close();filter(false);if(!await select(c))return;showSide(!x.a.includes(q));const nodes=$$('[data-row="'+i+'"]');nodes.forEach(node=>node.classList.add('found'));const line=reading.querySelector('[data-row="'+i+'"]');if(line)reading.scrollTop=line.offsetTop-30;if(!mobile.matches){l.scrollTop=nodes[0].offsetTop-30;r.scrollTop=nodes[1].offsetTop-30}setTimeout(()=>nodes.forEach(node=>node.classList.remove('found')),3200)};
   out.append(e)
  });$('searchSummary').textContent=n?'找到 '+n+' 条结果':'没有找到匹配内容'
 };
 field.onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing)$('results').firstElementChild?.click()}
}
$('search').onclick=search;
document.addEventListener('keydown',e=>{
 if(dialog.open)return;
 if((e.metaKey||e.ctrlKey)&&e.key.toLowerCase()==='k'){e.preventDefault();menus();search()}
 if(e.key==='Escape'){menus();if(document.body.classList.contains('focus-mode'))focusMode(false)}
});
window.addEventListener('resize',()=>{if(mobile.matches)reading=document.body.classList.contains('show-right')?r:l;align()});

;
// Loaded in an isolated, same-origin workspace frame. The session callback
// is bound to the person who opened it and is revoked on logout.
let remote,directory,live=false,composing=false,lastSync={},recovery=[],deferred=false;
const surface=$('workspace'),startup=$('startup');
const info=$('saveStatus');
const refreshBook=$('refreshBook');
// Keep the native text selection and the owning editor focused during reads.
refreshBook.onmousedown=e=>e.preventDefault();
refreshBook.onclick=()=>{
 if(!live)return;
 if(composing){toast('请先完成当前输入，再刷新。');return}
 remote.refresh(book);
};
function rememberPane(pane){
 const offset=pane.scrollTop,top=pane.getBoundingClientRect().top;
 const row=[...pane.querySelectorAll('.row')].find(el=>el.getBoundingClientRect().bottom>top+2&&el.offsetHeight);
 const y=row?.getBoundingClientRect().top;
 return ()=>{
  pane.scrollTop=offset;
  const target=row&&pane.querySelector('[data-row="'+row.dataset.row+'"]');
  if(target?.offsetHeight)pane.scrollTop+=target.getBoundingClientRect().top-y;
 };
}
function prepareRefresh(model){
 const field=document.activeElement,editing=field?.matches('#right .le-input');
 const k=editing?Number(field.closest('.row').dataset.row):null;
 const range=editing&&[field.selectionStart,field.selectionEnd,field.selectionDirection];
 const selection=selectionPanel.rememberSelection(model);
 if(composing||!selection||(editing&&model.rows[k].b!==ch.rows[k].b)){
  toast('当前选区或输入需要保留，请完成后再刷新。');return;
 }
 const panes=[rememberPane(l),rememberPane(r)],review=detailPanel.rememberReview();
 const scroll=$('toc').scrollTop;
 return ()=>{
  drawChapter(ch,[l.scrollTop,r.scrollTop]);
  $('toc').scrollTop=scroll;
  panes.forEach(restore=>restore());
  review();
  if(editing){
   const input=r.querySelector('[data-row="'+k+'"] .le-input');
   if(input){input.focus({preventScroll:true});input.setSelectionRange(...range)}
  }
  selection();progress();
 };
}
// Keep the original review operations, comment offsets and card grouping.
// Only the reader's coloured spans use these smaller UTF-16 intervals.
function paragraphMarks(row,analysis){
 if(!analysis.details.length)return analysis;
 const ops=analysis.details.flatMap(d=>d.ops);
 const line=/\r\n|[\r\n\u2028\u2029]/gu;
 const parts=new Map(),ids=new Set();
 for(const op of ops){
  if(!op.id||!op.after.match(line))continue;
  const edits=StudioReview.changes(op.before,op.after);
  parts.set(op,edits);
  if(edits.some(d=>op.after.slice(d.fromB,d.toB).match(line)))ids.add(op.id);
 }
 if(!ids.size)return analysis;
 const left=analysis.left.filter(r=>!ids.has(r.id)),right=analysis.right.filter(r=>!ids.has(r.id));
 const heads=[],originalHeads=[];
 function headEnd(text,start){
  let to=start,count=0;
  for(const ch of text.slice(start)){
   if(/[\r\n\u2028\u2029]/u.test(ch))break;
   to+=ch.length;
   if(!/\s/u.test(ch))count++;
   if(count===6||/[。！？!?；;…｡．.]/u.test(ch))break;
  }
  return to
 }
 for(const op of ops){
  if(!ids.has(op.id))continue;
  const {id,source,stage}=op;
  // A proposal can include unchanged text, several breaks and punctuation.
  for(const d of parts.get(op)||StudioReview.changes(op.before,op.after)){
   const a=op.fromA+d.fromA,b=op.fromB+d.fromB,end=op.fromB+d.toB;
   if(d.toA>d.fromA)left.push({id,source,stage,from:a,to:op.fromA+d.toA});
   let pos=b;
   for(const br of row.b.slice(b,end).matchAll(line)){
    const start=b+br.index;
    if(start>pos)right.push({id,source,stage,from:pos,to:start});
    pos=start+br[0].length;
    // Read beyond the proposal when it ends with the inserted newline.
    const to=headEnd(row.b,pos);
    heads.push({id,source,stage,from:start,to});
    // The equal run after a changed comma or inserted prefix starts at
    // toA/toB. Never search for repeated words or insert an original LF.
    const from=op.fromA+d.toA;
    if(to>end&&row.a[from]===row.b[end]&&from<row.a.length){
     const stop=headEnd(row.a,from);
     if(stop>from)originalHeads.push({id,source,stage,from,to:stop});
    }
   }
   if(pos<end||b===end)right.push({id,source,stage,from:pos,to:end});
  }
 }
 // A head must not mask an actual edit or a different reviewer's colour.
 function addHeads(target,starts){
  // Later heads bound earlier ones even when the original had no LF.
  for(const head of starts.sort((a,b)=>b.from-a.from)){
   if(target.some(m=>m.from<=head.from&&m.to>head.from))continue;
   for(const mark of target){
    if(mark.from>head.from&&mark.from<head.to)head.to=mark.from;
   }
   target.push(head);
  }
 }
 addHeads(left,originalHeads);
 addHeads(right,heads);
 const byStart=(a,b)=>a.from-b.from;
 return {...analysis,left:left.sort(byStart),right:right.sort(byStart)};
}
function select(c,pos){return canSwitchChapter(c)&&remote.open(c,pos)}
function decideReview(id,accept,stage){
 const item=StudioReview.pending(ch).find(p=>p.id===id);
 return !!item&&item.round===stage&&remote.review(item.k,id,stage,accept);
}
function decideFigure(id,accept,stage){
 const f=ch.figures?.find(p=>p.id===id);
 const expected=StudioReview.figureStatus(ch,id);
 return !!f&&(stage===1?expected==='pending':['firstAccepted','discussion'].includes(expected))&&remote.review(f.k,id,stage,accept);
}
function setStatus(state){
 lastSync=state;
 const {version,dirty,saving,opening,failure,remoteWaiting}=state;
 let text=opening?'同步中…':failure?.conflict?'需核对版本':failure?'同步失败，重试':
   saving?'正在同步…':dirty?'待同步':remoteWaiting?'载入新版本':'已同步 · v'+version;
 if(recovery.length&&!dirty&&!failure)text='查看保留输入';
 info.textContent=text;
 info.classList.toggle('warning',!!failure||!!recovery.length);
 info.title=failure?.message||'点击检查更新';
}
function showInputs(items,collision){
 if(dialog.open)dialog.close();
 modal(collision?'有修改尚未同步':'保留的输入','<div class="dialog-body" id="syncInputs"></div>');
 const content=$('syncInputs');
 const put=(tag,text)=>{const el=document.createElement(tag);el.textContent=text;content.append(el);return el};
 put('p',collision?'当前输入没有覆盖其他人的修改。载入新版后，仍可在本页查看和复制下方文字。':
  '这些输入仅留在本页，未再次提交。请核对新版后自行合并，退出前复制需要的内容。');
 for(const item of items){
   const action=item.replyTo?'回复':item.kind==='edit'?'正文':item.kind==='comment'?'留言':item.kind==='selection'?'选区评论':item.action==='discuss'?'待讨论':item.accept?'同意':'不同意';
   put('h3','第 '+item.chapter+' 章 · '+(item.k?'第 '+item.k+' 段':'标题')+' · '+action);
   if(item.targetLabel)put('p',item.targetLabel);
   if(item.rootText)put('blockquote',item.rootText).className='input-recovery';
   if(item.kind==='selection')put('blockquote',(item.side==='a'?'原稿':'修改稿')+' · '+item.quote).className='input-recovery';
   if(item.text!==undefined)put('p',item.text||'（清空）').className='input-recovery';
 }
 const action=put('button',collision?'载入最新版本并保留输入':'已核对，清除临时记录');
 action.type='button';action.className='primary';
 action.onclick=async()=>{
   if(collision){
     action.disabled=true;
     if(!await remote.reload()){action.disabled=false;return}
   }else recovery=[];
   dialog.close();remote.status();
 };
}
// Capture target details before the reader switches chapters.
function stamp(items){
 return items.map(item=>{
   const saved={...item,chapter:ch.id},ref=item.replyTo;
   const figure=item.id&&ch.figures?.find(f=>f.id===item.id);
   const labels=[];
   if(ref?.kind==='selection')labels.push('选区评论 #'+ref.seq);
   else if(figure||item.id?.startsWith('fig-'))labels.push('插图 '+(figure?.title||'')+'（'+item.id+'）');
   else if(item.id?.startsWith('manual-'))labels.push('手改 '+item.id+(item.editSeq?' · 批次 #'+item.editSeq:''));
   else if(item.id)labels.push('内容修改 '+item.id);
   if(ref){
     if(ref.kind==='comment')labels.push('原评论 #'+ref.seq);
     const root=remote.events.find(e=>e.seq===ref.seq&&e.kind===ref.kind);
     if(root){
       if(root.kind==='selection')labels.push((root.side==='a'?'原稿':'修改稿')+'「'+root.quote+'」');
       saved.rootText=(root.actor?.name||'未署名')+' · '+root.text;
     }
   }
   saved.targetLabel=labels.join(' · ');
   return saved;
 });
}
function activeEditor(){return composing||document.activeElement?.tagName==='TEXTAREA'}
function refreshShared({same,events,remote:external}){
 if(!live)return;
 if(composing){deferred=true;return}
 if(!same||external||events.some(e=>e.kind==='review')){
   drawChapter(ch,[l.scrollTop,r.scrollTop]);
 }else {
   const changedRows=new Set(events.map(e=>e.k).filter(Number.isInteger));
   for(const k of changedRows){
     if(ch.rows[k])refreshLine(k);
   }
   if(!changedRows.size)detailPanel.update(ch,analyses);
 }
 if(external)toast('已同步其他成员的修改。');
}
function waitForInput(){
 if(!activeEditor()&&deferred){deferred=false;refreshShared({same:true,events:[]})}
 if(!activeEditor()&&lastSync.remoteWaiting)remote?.poll();
}
surface.addEventListener('compositionstart',()=>{composing=true},true);
surface.addEventListener('compositionend',()=>{composing=false;setTimeout(waitForInput,0)},true);
surface.addEventListener('focusout',event=>{
 setTimeout(waitForInput,0);
});
info.onclick=()=>{
 if(recovery.length&&!remote.dirty()&&!lastSync.failure)showInputs(recovery,false);
 else remote.check();
};
document.addEventListener('keydown',event=>{
 if((event.metaKey||event.ctrlKey)&&event.key.toLowerCase()==='s'){
   event.preventDefault();
   if(!event.isComposing&&live)remote.check();
 }
});
window.addEventListener('beforeunload',event=>{
 if(live&&(remote?.dirty()||recovery.length||detailPanel.hasDrafts()||selectionPanel?.hasDraft?.())){event.preventDefault();event.returnValue=''}
});
window.openStudio=async session=>{
 if(live||!session?.user?.id||typeof session.request!=='function')return;
 live=true;
 const ui={
   lock:on=>{surface.inert=on},
   hidden:()=>document.hidden,
   editing:()=>activeEditor()||selectionPanel.selecting()||selectionPanel.hasDraft(),
   prepareRefresh,minVersion:c=>directory.version(c),
   refreshing(on){
    directory.pause(on);refreshBook.disabled=on;
    refreshBook.setAttribute('aria-busy',String(on));
    refreshBook.setAttribute('aria-label',on?'刷新中':'刷新');
    if(on)toast('正在刷新…');
   },
   status:setStatus,
   draw:(c,pos)=>{startup.hidden=true;surface.hidden=false;drawChapter(c,pos)},
   book:chapters=>{book=chapters;directory=mountDirectory(book,session);applyPrefs()},
   stats:(...args)=>directory.receive(...args),
   notice:toast,received:refreshShared,
   issue:(reason,items)=>{if(reason?.conflict)showInputs(stamp(items),true);else toast('暂时无法同步，请先重试。')},
   recovered:items=>{recovery.push(...stamp(items));toast('已保留本次输入，可在底部查看。')}
 };
 remote=StudioRemote.create(session,ui);
 try{await remote.start();if(live)directory.start()}
 catch(error){
   if(!live)return;
   directory?.dispose();remote.dispose();live=false;
   startup.hidden=false;surface.hidden=true;
   startup.querySelector('span').textContent='章节未能同步，请检查连接。';
   const retry=startup.querySelector('button');retry.hidden=false;
   retry.onclick=()=>{retry.hidden=true;window.openStudio(session)};
 }
};
window.syncStudio=async()=>{
 if(!live)return true;
 if(composing)return false;
 document.activeElement?.blur();
 return await remote.flush()&&!remote.dirty()&&!recovery.length&&!detailPanel.hasDrafts()&&!selectionPanel?.hasDraft?.();
};
window.closeStudio=()=>{
 stopUnread();
 live=false;directory?.dispose();selectionPanel?.dispose();remote?.dispose();recovery=[];book=[];ch=null;analyses=[];
 document.body.replaceChildren();
};

// Keep the two authenticated records and their native editors independent.
// Reading mode flows their mirrors together; the source pane stays unchanged.
function joinRecords(c){
 for(const {k,joinNext} of StudioReview.joins(c)){
  const pairs=[l,r].map(pane=>[k,joinNext].map(i=>pane.querySelector('[data-row="'+i+'"]')));
  if(!pairs.every(([a,b])=>a&&b&&a.nextElementSibling===b))continue;
  for(const [a,b] of pairs){
   const group=document.createElement('div');
   group.className='joined-records';
   a.before(group);group.append(a,b);
   if(!r.contains(group))continue;
   const toggle=document.createElement('button');
   toggle.type='button';toggle.className='join-edit';
   const set=open=>{
    group.classList.toggle('join-reading',!open);
    toggle.setAttribute('aria-expanded',String(open));
    toggle.textContent=open?'分开编辑中 · 返回合段预览':'已合段预览 · 分开编辑';
    for(const mirror of group.querySelectorAll('.le-mirror'))mirror.setAttribute('aria-hidden',String(open));
   };
   toggle.onclick=()=>{set(group.classList.contains('join-reading'));align()};
   group.append(toggle);set(false);
  }
 }
}
