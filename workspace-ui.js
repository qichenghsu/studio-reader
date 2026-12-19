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
        } else if(d.status==='firstAccepted' && d.round===1 && Number.isInteger(d.k)) {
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
    // Only a saved first pass for this particular suggestion unlocks round
    // two. A pending entry alone (including an old draft) cannot grant it.
    for(const p of s.pending) {
      p.round=s.decisions.some(d=>d.id===p.id && d.k===p.k && d.status==='firstAccepted')?2:1;
    }
    return pending(c);
  }

  function decide(c,id,accept,round=1) {
    const s=states.get(c),index=s?.pending.findIndex(p=>p.id===id)??-1;
    if(index<0 || typeof accept!=='boolean')return false;
    const p=s.pending[index], row=c.rows[p.k];
    if(round!==p.round || !row.b.startsWith(p.after,p.start))return false;
    if(round===1 && accept) {
      record(s,p,'firstAccepted',1);
      p.round=2;
      return true;
    }
    if(!accept) {
      row.b=cut(row.b,p.start,p.after.length,p.before);
      for(let i=index+1;i<s.pending.length;i++) {
        const q=s.pending[i];
        if(q.k===p.k)q.start+=p.before.length-p.after.length;
      }
    }
    s.pending.splice(index,1);
    record(s,p,accept?'accepted':'rejected',round);
    return true;
  }

  // Figures use the same decisions but never change the manuscript or
  // participate in text offsets, even when anchored to the same paragraph.
  function figureStatus(c,id) {
    const figure=list(c.figures).find(f=>f.id===id);
    if(!figure)return null;
    return states.get(c)?.decisions.find(d=>d.id===id && d.k===figure.k)?.status||'pending';
  }
  function decideFigure(c,id,accept,round=1) {
    const s=states.get(c), figure=list(c.figures).find(f=>f.id===id);
    if(!s || !figure || typeof accept!=='boolean')return false;
    const current=figureStatus(c,id);
    if(!((round===1 && current==='pending') || (round===2 && current==='firstAccepted')))return false;
    record(s,figure,accept?(round===1?'firstAccepted':'accepted'):'rejected',round);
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

  return {init,edit,restore,diff,changes,decide,confirmed,committed,pending,snapshot,conflicts,
    figureStatus,decideFigure,comment,comments};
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

  function paint(out,start,end,ops,side) {
    // A single source colours the complete sentence. When intents overlap
    // within one sentence, switch colour at the next edit, without gaps.
    // A zero-length counterpart still gets an anchor for an absent sentence.
    let i=0;
    while (i<ops.length) {
      const op=ops[i];
      const from=i===0 ? start : op['from'+side];
      let j=i+1;
      while (j<ops.length && ops[j].source===op.source && ops[j].id===op.id) j++;
      const to=j===ops.length ? end : ops[j]['from'+side];
      const prev=out[out.length-1];
      if (prev && prev.to===from && prev.source===op.source && prev.id===op.id) prev.to=to;
      else out.push({from,to,source:op.source,id:op.id});
      i=j;
    }
  }

  const breaks = text => (text.match(/\r\n|[\r\n\u2028\u2029]/g)||[]).length;
  function analyze(row,diff) {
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
      paint(left,fromA,toA,batch,'A');
      paint(right,fromB,toB,batch,'B');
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
  function forRow(c,k) {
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
    return analyze(row,diff);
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
  return ' data-from="'+from+'" data-to="'+to+'"'+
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
 function mirrored(state,ranges=[]){
  const {raw,slots}=state;
  const rangesAt=new Map(),anchors=new Map();
  for(const change of ranges){
   const a=Math.max(0,change.from),b=Math.min(raw.length,change.to);
   if(a===b)anchors.set(a,change);
   for(let i=a;i<b;i++)rangesAt.set(i,change)
  }
  function anchor(at){
   const change=anchors.get(at);
   return change?'<span aria-hidden="true" class="le-anchor '+sourceClass(change.source)+'"'+mark(change,at,at)+'></span>':''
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
    const offsets=marker?mark(marker,gap.from,end):'';
    result+='<span aria-hidden="true" class="le-indent'+style+'"'+offsets+'>'+gap.spacer+'</span>';
    for(let j=gap.at;j<gap.after;j++)result+=anchor(j);
    i=gap.after;continue
   }
   result+=anchor(i);
   if(i===raw.length)break;
   const change=rangesAt.get(i);
   const start=i++;
   while(i<raw.length&&i!==slots[slot]?.from&&!anchors.has(i)&&rangesAt.get(i)===change)i++;
   const text=esc(raw.slice(start,i));
   result+=change?'<span class="le-text '+sourceClass(change.source)+'"'+mark(change,start,i)+'>'+text+'</span>':text
  }
  return result
 }
 function html({text='',ranges=[],k,prefix,editable,label}){
  const kind=k===0?'title':prefix?'list':'body';
  const view=layout(text,kind);
  // HTML parsers remove one initial LF immediately after a textarea start tag.
  const initial=editable&&ranges.length?' data-ranges="'+attr(JSON.stringify(ranges.map(({from,to,source,id})=>({from,to,source,id}))))+'"':'';
  const control=editable?'<textarea rows="1" spellcheck="false" autocomplete="off" autocapitalize="off" class="le-input" aria-label="'+attr(label||'修改稿')+'"'+initial+'>\n'+esc(view.display)+'</textarea>':'';
  return '<span class="passage le-passage" data-kind="'+kind+'" data-raw="'+attr(text)+'">'+
   control+'<span class="le-mirror"'+(editable?' aria-hidden="true"':'')+'>'+mirrored(view,ranges)+'</span></span>'
 }
 function session(p){
  if(!sessions.has(p)){
   const view=layout(p.dataset.raw,p.dataset.kind);
   delete p.dataset.raw;
   const ranges=JSON.parse(p.querySelector('.le-input')?.dataset.ranges||'[]');
   sessions.set(p,{view,ranges,undo:[],redo:[],before:null,composition:null,composing:false})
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
  if(target)return result(target);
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
    if(x>=r.left-pad&&x<r.right+(anchor?pad:0))return result(m)
   }
  }
  // Never snap a click in uncoloured space to a nearby caret position.
  if(measured||!field)return null;
  const s=session(p),pos=toRaw(s.view,field.selectionStart);
  const at=marks.find(m=>+m.dataset.from===pos)||
    marks.find(m=>+m.dataset.from<pos&&pos<+m.dataset.to)||
    marks.find(m=>m.classList.contains('le-break')&&+m.dataset.to===pos);
  if(at)return result(at);
  const range=(ranges||s.ranges).find(r=>r.from===pos||(r.from<pos&&pos<r.to));
  return range?{k,...range,element:null}:null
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
   p.querySelector('.le-mirror').innerHTML=mirrored(s.view,ranges)
  }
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
 return {html,mount,paint,value,focus,hit,toViewOffset:(p,n)=>toView(session(p).view,n)}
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
 function render({title,layout,items}){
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
      }else if(event.kind==='comment'){
        if(event.id!==target.id||typeof event.text!=='string'||!event.text.trim())continue;
      }else if(event.kind==='review'){
        if(target.manual||event.id!==target.id||typeof event.accept!=='boolean'||
           (event.round!==1&&event.round!==2))continue;
      }else continue;
      // Network retries may repeat a row. Identical comments committed at
      // different sequence numbers are distinct and must both survive.
      if(Number.isSafeInteger(event.seq)){
        if(seen.has(event.seq))continue;
        seen.add(event.seq);
      }
      list.push(event);
    }
    return list.sort((a,b)=>(a.seq??a.version??0)-(b.seq??b.version??0));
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
    const action=kind==='edit'?'修改了本段':kind==='review'?
      stage+(accept?'同意':'不同意'):stage+'留言';
    const entry=element('li','sh-entry sh-'+kind);
    if(kind==='review')entry.classList.add(accept?'sh-yes':'sh-no');
    const line=element('div','sh-byline');
    line.append(element('bdi','sh-name',nameOf(event)),element('span','sh-action',action),timestamp(event.at));
    entry.append(line);
    if(kind==='comment'){
      const note=element('p','sh-message',event.text);
      note.dir='auto';
      entry.append(note);
    }
    return entry;
  }
  function render(props){
    const target=scope(props), entries=records(target,props.events);
    const root=element('section','sh-history');
    root.setAttribute('aria-label',target.manual?'本段修改与留言记录':'建议与审阅记录');
    const top=element('div','sh-top');
    root.append(top);
    if(!target.manual){
      top.append(element('bdi','sh-name sh-seed','Codex'),element('span','sh-action',
        target.kind==='figures'?'提出插图建议':'提出修改建议'));
    }else if(!entries.some(e=>e.kind==='edit')){
      top.append(element('bdi','sh-name','未署名'),element('span','sh-action','修改了本段'));
    }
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
  return Object.freeze({render,author});
})();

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
  function mount({host,toggle,locate,locateFigure,onResize,onDecide,onDecideFigure}) {
    let chapter, analyses, round=1, tab='content', narrow, mobileOpen=false;
    let decisions=new Map(), pending=new Map(), proposals=new Map();
    const reviewers=['','一审','二审'];
    const title=node('div','md-top');
    const caption=node('small','md-caption');
    const close=button('md-close icon','×','收起审阅',()=>{setOpen(false);toggle.focus({preventScroll:true})});
    const roles=node('div','md-rounds');
    roles.setAttribute('role','group');
    roles.setAttribute('aria-label','当前审阅人');
    roles.hidden=true;
    title.append(node('h2','','审阅'),caption,roles,close);
    const tabs=node('div','md-tabs');
    tabs.setAttribute('role','tablist');
    tabs.setAttribute('aria-label','审阅类型');
    const issues=node('details','md-conflicts');
    const views={};
    // Keep separate scroll positions, highlighted cards and input elements.
    for(const [key,label] of [['content','内容'],['figures','插图']]) {
      const choice=button('md-tab',label,label,()=>setTab(key));
      choice.id='md-tab-'+key;
      choice.dataset.tab=key;
      choice.setAttribute('role','tab');
      choice.setAttribute('aria-controls','md-'+key);
      choice.onkeydown=e=>{
        if(!['ArrowRight','ArrowLeft','Home','End'].includes(e.key))return;
        e.preventDefault();
        const next=e.key==='Home'?'content':e.key==='End'?'figures':tab==='content'?'figures':'content';
        setTab(next);
        views[next].choice.focus({preventScroll:true});
      };
      tabs.append(choice);
      const scroll=node('div','md-scroll');
      scroll.id='md-'+key;
      scroll.setAttribute('role','tabpanel');
      scroll.setAttribute('aria-labelledby',choice.id);
      const cards=node('div','md-list');
      const empty=node('p','md-empty',key==='content'?'本章暂无内容修改':'本章暂无插图建议');
      if(key==='content')scroll.append(issues);
      scroll.append(cards,empty);
      views[key]={key,choice,scroll,cards,empty,rows:[],selected:null,offset:0};
    }
    host.replaceChildren(title,tabs,views.content.scroll,views.figures.scroll);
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
    function setTab(key) {
      if(!Object.hasOwn(views,key))return;
      const changed=tab!==key;
      if(changed) {
        finishComment();
        views[tab].offset=views[tab].scroll.scrollTop;
      }
      tab=key;
      for(const view of Object.values(views)) {
        view.scroll.hidden=view.key!==tab;
        view.choice.setAttribute('aria-selected',String(view.key===tab));
        view.choice.tabIndex=view.key===tab?0:-1;
      }
      if(changed)views[tab].scroll.scrollTop=views[tab].offset;
      showRoles();
    }
    function showRoles() {
      roles.hidden=false;
      roles.textContent=round?reviewers[round]+'权限':'编辑与留言';
    }
    function activate(view,item) {
      view.selected?.card.classList.remove('md-active');
      view.selected?.card.removeAttribute('aria-current');
      view.selected=item;
      if(item) {
        item.card.classList.add('md-active');
        item.card.setAttribute('aria-current','true');
      }
    }
    // Scroll only this rail, without moving the text selection or editor.
    function reveal(item) {
      const view=views[item.tab];
      setOpen(true);
      setTab(item.tab);
      activate(view,item);
      const area=view.scroll.getBoundingClientRect(), target=item.card.getBoundingClientRect();
      view.scroll.scrollTop+=target.top-area.top-Math.max(0,(area.height-target.height)/2);
    }
    function find(view,k,id,fromB,fromA) {
      const group=view.rows[k]||[];
      if(id)return group.find(item=>item.id===id);
      const manual=group.filter(item=>!item.id);
      const side=fromB===undefined?'fromA':'fromB', at=fromB??fromA??0;
      // The painted range may begin before its first changed word.
      return manual.find(item=>item.ops.at(-1)[side]>=at)||manual.at(-1);
    }
    function select(k,id,fromB,fromA) {
      const item=find(views.content,k,id,fromB,fromA);
      if(item)reveal(item);
      return !!item;
    }
    function selectFigure(k,id) {
      const item=find(views.figures,k,id);
      if(item)reveal(item);
      return !!item;
    }
    function jump(item) {
      reveal(item);
      if(item.figure)locateFigure(item.k,item.id);
      else locate(item.k,item.fromB,item.fromA,item.id);
    }
    function addComment(item) {
      const {card,k}=item;
      const id=item.id||'manual-'+chapter.id+'-'+k;
      const owner=chapter;
      card.append(StudioHistory.render({
        chapter:chapter.id,k,id:item.id,kind:item.tab,events:remote.events,actor:remote.user
      }));
      const field=node('textarea','md-comment');
      field.rows=1;
      field.placeholder='留言或建议';
      field.setAttribute('aria-label',name(k)+'，以'+remote.user.name+'的身份留言');
      field.value=remote.note(id);
      let sent=field.value,composing=false;
      function updateNote(){
        if(composing||owner!==chapter||sent===field.value||!card.isConnected)return;
        if(remote.comment(k,id,field.value))sent=field.value;
      }
      field.oncompositionstart=()=>{composing=true};
      field.oninput=e=>{if(!e.isComposing)updateNote()};
      field.oncompositionend=field.onblur=()=>{composing=false;updateNote()};
      field.onfocus=()=>activate(views[item.tab],item);
      card.append(field);
    }

    function addActions(item) {
      const {id,k,round:stage,card}=item;
      if(stage!==round)return;
      const actions=node('div','md-actions');
      for(const accept of [true,false]) {
        const text=accept?'同意':'不同意';
        actions.append(button(accept?'md-accept':'md-reject',text,reviewers[stage]+'，'+text+name(k)+'的建议',event=>{
          const view=views[item.tab];
          if(event?.detail>1||round!==stage||tab!==item.tab||!view.rows[k]?.includes(item))return;
          finishComment();
          activate(view,item);
          const decide=item.figure?onDecideFigure:onDecide;
          decide(id,accept,stage);
        }));
      }
      card.append(actions);
    }
    function entry(item) {
      const {k,id,ops,figure}=item;
      const proposal=figure||proposals.get(id);
      const decision=decisions.get(id);
      const state=figure?StudioReview.figureStatus(chapter,id):decision?.status;
      const stage=item.round=figure?(state==='pending'?1:state==='firstAccepted'?2:null):pending.get(id);
      item.second=stage===2||decision?.round===2;
      const rejected=state==='rejected';
      const kind=rejected?'rejected':stage?'assistant':'manual';
      const card=item.card=node('article','md-change md-'+kind);
      card.dataset.k=String(k);
      if(id)card.dataset.id=id;
      if(stage)card.dataset.round=String(stage);
      const bar=node('div','md-bar');
      const label=stage===2?'一审通过，待二审':stage===1?'待一审':
        rejected?(decision?.round===2?'二审不同意':decision?.round===1?'一审不同意':'已撤回'):
        !id||state==='manual'?'手改':decision?.round===2?'两审通过':'已同意';
      bar.append(node('b','',name(k)),node('span','md-origin md-'+kind,label),
        button('md-locate','定位','定位到'+name(k)+(figure?'的插图':'的修改'),()=>jump(item)));
      card.append(bar);
      if(figure?.title)card.append(node('h3','md-figure-title',figure.title));
      const note=proposal?.note||(figure?'':brief(ops,''));
      if(note)card.append(node('p','md-action detail-note',note));
      if(rejected&&proposal) {
        const preview=node('details','md-preview');
        preview.append(node('summary','',figure?'回看已撤回的插图':'回看已撤回的建议'));
        if(figure)preview.ontoggle=()=>{
          if(preview.open&&preview.children.length===1)preview.append(StudioFigures.render(figure));
        };
        else preview.append(node('p','',proposal.after||'建议删除这段文字。'));
        card.append(preview);
      }
      addComment(item);
      if(stage)addActions(item);
      return card;
    }
    function contentItems(k) {
      const list=describe(k,analyses[k]);
      // Keep withdrawn proposals and their comments at the original position.
      for(const p of proposals.values()) {
        if(p.k!==k||list.some(item=>item.id===p.id))continue;
        const status=decisions.get(p.id)?.status;
        if(!['accepted','rejected','manual'].includes(status))continue;
        list.push({k,id:p.id,fromA:p.start,fromB:p.start,ops:[p]});
      }
      return list.sort((a,b)=>a.fromA-b.fromA);
    }
    function update(c, source, k) {
      const changed=chapter!==c, reset=changed||views.content.rows.length!==c.rows.length;
      const all=reset||!Number.isInteger(k);
      chapter=c;
      analyses=source;
      if(changed) {
        round=remote.role;
        caption.textContent='第 '+c.id+' 章';
        issues.open=false;
      }
      proposals=new Map((c.suggestions||[]).map(p=>[p.id,p]));
      pending=new Map(StudioReview.pending(c).map(p=>[p.id,p.round||1]));
      decisions=new Map(StudioReview.committed(c).decisions.map(d=>[d.id,d]));
      if(all) {
        const conflicts=StudioReview.conflicts(c);
        issues.hidden=!conflicts.length;
        issues.replaceChildren(node('summary','',conflicts.length+' 条建议未应用，已保留你的文字'),
          ...conflicts.map(p=>node('p','',name(p.k)+'　'+p.reason)));
      }
      for(const view of Object.values(views)) {
        if(reset) {
          view.rows=[];
          view.cards.replaceChildren(...c.rows.map(()=>node('div','md-group')));
          view.scroll.scrollTop=view.offset=0;
          view.selected=null;
        }
        const fill=i=>{
          const group=view.cards.children[i];
          // A background refresh must not detach a live Chinese IME input.
          if(document.activeElement?.classList.contains('md-comment')&&group.contains(document.activeElement))return;
          view.rows[i]=view.key==='content'?contentItems(i):
            (c.figures||[]).filter(f=>f.k===i).map(figure=>({k:i,id:figure.id,figure}));
          for(const item of view.rows[i])item.tab=view.key;
          group.replaceChildren(...view.rows[i].map(entry));
        };
        if(all)c.rows.forEach((_,i)=>fill(i));else fill(k);
        if(view.selected&&(all||view.selected.k===k)) {
          const {k,id,fromB,fromA}=view.selected;
          activate(view,find(view,k,id,fromB,fromA));
        }
        view.empty.hidden=view.key==='content'&&!issues.hidden||view.rows.some(group=>group?.length);
      }
      setTab(tab);
      layout();
    }
    return {update,setOpen,select,selectFigure,setTab,getTab:()=>tab,getRound:()=>round};
  }
  return {mount,proposalNote};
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
      if(last&&!last.requestId&&op.kind!=='review'&&op.kind===last.kind&&last.k===op.k&&last.id===op.id){
        last.text=op.text;
      }else queue.push(op);
      status();
      if(op.kind==='review'){lock();flush()}else schedule();
      return true;
    }
    function edit(k,text){return push({kind:'edit',k,text})}
    function comment(k,id,text){
      if(!push({kind:'comment',k,id,text}))return false;
      myNotes.set(id,text);
      return true;
    }
    function review(k,id,round,accept){
      if(failure||role!==round||!role||queue.some(op=>op.kind==='review'))return false;
      return push({kind:'review',k,id,round,accept});
    }
    function localInputs(){
      const items=new Map();
      for(const op of queue)items.set(op.kind+':'+(op.id||op.k),{...op});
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
              if(error.code!=='NO_CHANGE')throw error;
              lastState=error.current||await request(path);
              if(lastState.version!==version)throw error;
            }
            if(!active)return false;
            if(!Number.isSafeInteger(lastState.version)||lastState.version<version)
              throw Error('服务未返回有效版本，请重试。');
            version=lastState.version;
            queue.shift();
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
      if(!active||!current||opening||polling||dirty()||saving||ui.hidden())return;
      const c=current,base=version;
      polling=true;
      try{
        const state=await request(endpoint(c.id)+'?since='+base);
        if(!active||current!==c||opening||dirty()||saving||base!==version)return;
        if(state.version>base&&!state.unchanged){
          if(ui.editing()){remoteWaiting=true;status();return}
          install(c,state);
          ui.received({same:false,events:[],remote:true});
        }
        if(failure?.poll)failure=null;
      }catch(error){
        if(active&&!dirty())failure={poll:true,message:'暂时无法刷新，请重试。'};
      }finally{polling=false;status()}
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
    return Object.freeze({start,open,edit,review,comment,status,dirty,flush,poll,reload,dispose,user,role,
      note:id=>myNotes.get(id)||'',get events(){return events},
      check:()=>failure?.conflict?ui.issue(failure,localInputs()):dirty()?flush():poll()});
  }
  return {create};
})();

;
'use strict';
const $=id=>document.getElementById(id), $$=s=>[...document.querySelectorAll(s)];
const paths={
 undo:'M9 4L3 10l6 6M4 10h10a6 6 0 0 1 6 6v3',
 books:'M4 4v16m4-16v16m4-16v16m3-16 5 15',
 sidebar:'M4 3.5h16a1.5 1.5 0 0 1 1.5 1.5v14a1.5 1.5 0 0 1-1.5 1.5H4A1.5 1.5 0 0 1 2.5 19V5A1.5 1.5 0 0 1 4 3.5ZM9 4v16',
 columns:'M3 4h18v16H3zM12 4v16',diff:'M3 6h8m3 0h7m-4-3v6M3 12h9m-9 6h7m4 0h7',
 x:'M5 5l14 14M5 19 19 5',prev:'M15 5l-7 7 7 7',next:'M9 5l7 7-7 7',down:'M5 9l7 7 7-7',
 folder:'M2 7V5a1 1 0 0 1 1-1h6l2 2h10a1 1 0 0 1 1 1v12a1 1 0 0 1-1 1H3a1 1 0 0 1-1-1V7ZM2 9h20',
 file:'M5 2h9l5 5v15H5zM14 2v6h5M9 12h6M9 16h6',
 search:'M18 10.5a7.5 7.5 0 1 1-15 0 7.5 7.5 0 0 1 15 0ZM16 16l5 5',
 expand:'M3 9V4h5m8 0h5v5m0 6v5h-5M8 20H3v-5',shrink:'M8 4v5H3m18 0h-5V4m0 16v-5h5M3 15h5v5',
 download:'M12 3v12m-5-5 5 5 5-5M3 15v5h18v-5',
 book:'M12 6q-4-3-10-1v14q6-2 10 1 4-3 10-1V5q-6-2-10 1v14',
 lock:'M5 10h14v11H5zM8 10V7a4 4 0 0 1 8 0v3',
 pen:'M4 20l1-5L17 3q1-1 2 0l2 2q1 1 0 2L9 19zM15 5l4 4M14 20h7',
 link:'M10 13a4.5 4.5 0 0 0 6.6.3l3.5-3.5a4.5 4.5 0 0 0-6.4-6.4l-2 2M14 11a4.5 4.5 0 0 0-6.6-.3l-3.5 3.5a4.5 4.5 0 0 0 6.4 6.4l2-2',
 unlink:'M14 8l3-3a3 3 0 0 1 4 4l-3 3M10 16l-3 3a3 3 0 0 1-4-4l3-3M3 3l18 18',
 checkCircle:'M22 12a10 10 0 1 1-20 0 10 10 0 0 1 20 0ZM7.5 12l3 3 6-6',minus:'M5 12h14',plus:'M5 12h14M12 5v14'
};
const svg=n=>'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.75" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="'+paths[n]+'"/></svg>';
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
$$('[data-ico]').forEach(e=>e.innerHTML=svg(e.dataset.ico));
const l=$('left'),r=$('right'),mobile=matchMedia('(max-width:680px)');
let book=[],ch,token,folder,changes=false,sync=true,reading=l,prefs={size:18,font:'serif',space:2},positions={},timer;
prefs.highlight=true;
const changed=(x,k,c=ch)=>x.a!==x.b||x.pa!==x.pb||StudioReview.pending(c).some(item=>item.k===k);
function visibleFigures(c){
 return (c.figures||[]).filter(fig=>StudioReview.figureStatus(c,fig.id)!=='rejected')
}
function inFilter(x,k,c=ch){
 return changed(x,k,c)||visibleFigures(c).some(fig=>fig.k===k)
}
function count(c){
 const affected=new Set(StudioReview.pending(c).map(item=>item.k));
 for(const fig of visibleFigures(c))affected.add(fig.k);
 c.rows.forEach((x,k)=>{if(x.a!==x.b||x.pa!==x.pb)affected.add(k)});
 return affected.size
}
const pad=n=>(''+n).padStart(2,'0');
function toast(s){$('toast').textContent=s;$('toast').hidden=false;clearTimeout(timer);timer=setTimeout(()=>$('toast').hidden=true,3200)}
function toc(){
 $('chapterCount').textContent=book.length+' 章';
 $('toc').replaceChildren();
 for(let i=1;i<=Number(book.at(-1).id);i++){
  const c=book.find(e=>+e.id===i),e=document.createElement(c?'button':'div');
  e.innerHTML='<small>'+pad(i)+'</small>'+(c?esc(c.title):'待补充');
  if(c){e.setAttribute('aria-current',c===ch);e.onclick=()=>select(c);if(count(c))e.innerHTML+='<em>'+count(c)+'</em>';else if(c===ch)e.innerHTML+=svg('book')}
  else e.className='missing';
  $('toc').append(e)
 }
}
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
 $('paragraphCount').textContent='修改稿 '+paragraphs+' 段';
 for(const [id,key] of [['leftCount','a'],['rightCount','b']]){
  $(id).textContent=ch.rows.reduce((s,row)=>s+[...row[key].replace(/\s/g,'')].length,0).toLocaleString('en-US')+' 字'
 }
 remote.status()
}
// Analyze raw text once per changed row. The reader uses sentence ranges,
// while the panel groups the edits into short, navigable descriptions.
let analyses=[];
const detailPanel=StudioDetails.mount({
 host:$('detailPanel'),toggle:$('detailToggle'),locate:locateEdit,onResize:align,
 onDecide:decideReview,onDecideFigure:decideFigure,locateFigure,

});
function analyzeLine(c,k){return StudioSentences.forRow(c,k)}
function locateEdit(k,fromB=0,fromA=fromB,id){
 if(changes&&!r.querySelector('[data-row="'+k+'"]'))filter(false);
 showSide(true);
 reading=r;
 for(const pane of [r,l]){
  const row=pane.querySelector('[data-row="'+k+'"]');
  if(!row)continue;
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
 return '<article data-row="'+k+'" class="row'+(changed(x,k)?' changed':'')+(pending?' pending':'')+'">'+number+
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
 const label=status==='accepted'?'两审通过':status==='firstAccepted'?'待二审':'待一审';
 slot.dataset.status=status;
 slot.querySelector('.figure-status').textContent='插图 · '+label;
 slot.setAttribute('aria-label','审阅插图《'+fig.title+'》，'+label);
}
function insertFigure(fig){
 const row=r.querySelector('[data-row="'+fig.k+'"]');
 if(!row)return;
 const slot=document.createElement('div'),label=document.createElement('div');
 slot.className='figure-slot';slot.dataset.figureId=fig.id;
 slot.tabIndex=0;slot.setAttribute('role','button');
 label.className='figure-status';
 slot.append(label,StudioFigures.render(fig));
 setFigureStatus(slot,fig);
 slot.onclick=e=>{
  if(e.detail&&document.getSelection()?.isCollapsed===false)return;
  detailPanel.selectFigure(fig.k,fig.id)
 };
 slot.onkeydown=e=>{
  if(e.key==='Enter'||e.key===' '){e.preventDefault();slot.click()}
 };
 row.append(slot)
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
function drawChapter(c,pos){
 if(ch)positions[ch.id+changes]=[l.scrollTop,r.scrollTop];
 ch=c;drawer(false);toc();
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
 for(const fig of visibleFigures(c))insertFigure(fig);
 detailPanel.update(c,analyses);
 const p=pos||positions[c.id+changes]||[0,0];
 align();l.scrollTop=p[0];r.scrollTop=p[1];progress();
}
function sizePair(left,right){
 left.style.minHeight=right.style.minHeight='';
 if(!mobile.matches&&sync){
  const h=Math.ceil(Math.max(left.getBoundingClientRect().height,right.getBoundingClientRect().height));
  left.style.minHeight=right.style.minHeight=h+'px';
  l.scrollTop=r.scrollTop
 }
}
function editLine(passage,value,composing=false){
 const row=passage.closest('.row'),k=Number(row.dataset.row);
 if(!ch.rows[k]||!r.contains(passage))return;
 reading=r;
 if(composing){sizePair(l.querySelector('[data-row="'+k+'"]'),row);return}
 if(StudioReview.edit(ch,k,value))remote.edit(k,value);
 refreshLine(k)
}
// A decision may change just the round, just the colour, or the text.
// Repaint the two mirrors in place so the native edit control survives.
function refreshLine(k){

 const x=ch.rows[k],selector='[data-row="'+k+'"]';
 const row=r.querySelector(selector),old=l.querySelector(selector);
 analyses[k]=analyzeLine(ch,k);
 updateStats();detailPanel.update(ch,analyses,k);
 if(!row||!old)return;
 const passage=row.querySelector('.passage');
 StudioLines.paint(old.querySelector('.passage'),lineOptions(x,k,false,analyses[k]));
 StudioLines.paint(passage,lineOptions(x,k,true,analyses[k]));
 const pending=StudioReview.pending(ch).some(item=>item.k===k);
 for(const el of [old,row]){
  el.classList.toggle('changed',changed(x,k));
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
 if(!prefs.highlight||event.button>0||event.detail>1)return;
 const hit=StudioLines.hit(event);
 if(!hit)return;
 const pane=event.currentTarget,{k,id,from,element}=hit;
 const anchor=$('detailPanel').hidden?readingAnchor(element,event.clientX,event.clientY):null;
 const before=anchor?.getBoundingClientRect().top;
 if(pane===r)detailPanel.select(k,id,from);
 else detailPanel.select(k,id,undefined,from);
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
 pane.onmouseover=e=>{const a=e.target.closest('.row');$$('.hover').forEach(x=>x.classList.remove('hover'));if(a)$$('[data-row="'+a.dataset.row+'"]').forEach(x=>x.classList.add('hover'))};
 pane.onmouseleave=()=>$$('.hover').forEach(x=>x.classList.remove('hover'));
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
 const approved=StudioReview.confirmed(c),pending=StudioReview.pending(c);
 const lines=[];
 // Do not copy visual paragraph indents.
 const bodyStart=/^[\s\u200B\u2060\uFEFF]+/u;
 c.rows.forEach((row,k)=>{
  if(k===0||row.j===null)return; // The title is a separate row, even if edited.
  const value=k===index&&!pending.some(item=>item.k===k)?StudioLines.value(input.closest('.passage')):approved[k];
  let prefix=row.pb;
  for(const line of value.split(/\r\n?|[\n\u2028\u2029]/u)){
   const text=line.replace(bodyStart,'');
   if(!text)continue;
   // Spacing after a list marker is internal, not a paragraph indent.
   lines.push(prefix?prefix+line:text);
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
function drawer(open){
 document.body.classList.toggle('drawer',open);
 for(const button of [$('toggleAside'),$('crumb')])button.setAttribute('aria-expanded',open);
 if(open)$('toc').querySelector('[aria-current=true]')?.focus()
}
$('toggleAside').onclick=$('crumb').onclick=()=>drawer(true);
$('scrim').onclick=$('closeAside').onclick=()=>{drawer(false);$('toggleAside').focus()};
function focusMode(v){document.body.classList.toggle('focus-mode',v);$('focus').innerHTML=svg(v?'shrink':'expand');$('focus').title=v?'退出专注阅读':'专注阅读';align()}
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
 modal('搜索全书','<input id="query" placeholder="输入字词或章节名" type="search" autocomplete="off" aria-label="搜索全书"><div id="searchSummary"></div><div id="results"></div>');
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
 if(e.key==='Escape'){menus();if(document.body.classList.contains('drawer')){$('closeAside').click();return}if(document.body.classList.contains('focus-mode'))focusMode(false)}
});
window.addEventListener('resize',()=>{if(mobile.matches)reading=document.body.classList.contains('show-right')?r:l;align()});

;
// Loaded in an isolated, same-origin workspace frame. The session callback
// is bound to the person who opened it and is revoked on logout.
let remote,live=false,composing=false,lastSync={},recovery=[],deferred=false;
const surface=$('workspace'),startup=$('startup');
const info=$('saveStatus');
function select(c,pos){return remote.open(c,pos)}
function decideReview(id,accept,stage){
 const item=StudioReview.pending(ch).find(p=>p.id===id);
 return !!item&&item.round===stage&&remote.review(item.k,id,stage,accept);
}
function decideFigure(id,accept,stage){
 const f=ch.figures?.find(p=>p.id===id);
 const expected=StudioReview.figureStatus(ch,id);
 return !!f&&expected===(stage===1?'pending':'firstAccepted')&&remote.review(f.k,id,stage,accept);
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
   const action=item.kind==='edit'?'正文':item.kind==='comment'?'留言':item.accept?'同意':'不同意';
   put('h3','第 '+item.chapter+' 章 · '+(item.k?'第 '+item.k+' 段':'标题')+' · '+action);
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
function stamp(items){return items.map(item=>({...item,chapter:ch.id}))}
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
 const item=event.target.closest('.md-change');
 if(item&&event.target.classList.contains('md-comment')){
   const id=item.dataset.id||undefined,k=Number(item.dataset.k);
   const kind=item.closest('#md-figures')?'figures':'content';
   setTimeout(()=>{
     if(!live||!item.isConnected)return;
     const old=item.querySelector('.sh-history');
     if(old)old.replaceWith(StudioHistory.render({chapter:ch.id,id,k,kind,events:remote.events,actor:remote.user}));
   },0);
 }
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
 if(live&&(remote?.dirty()||recovery.length)){event.preventDefault();event.returnValue=''}
});
window.openStudio=async session=>{
 if(live||!session?.user?.id||typeof session.request!=='function')return;
 live=true;
 const ui={
   lock:on=>{surface.inert=on},
   hidden:()=>document.hidden,
   editing:activeEditor,
   status:setStatus,
   draw:(c,pos)=>{startup.hidden=true;surface.hidden=false;drawChapter(c,pos)},
   book:chapters=>{book=chapters;applyPrefs()},
   notice:toast,received:refreshShared,
   issue:(reason,items)=>{if(reason?.conflict)showInputs(stamp(items),true);else toast('暂时无法同步，请先重试。')},
   recovered:items=>{recovery.push(...stamp(items));toast('已保留本次输入，可在底部查看。')}
 };
 remote=StudioRemote.create(session,ui);
 try{await remote.start()}
 catch(error){
   if(!live)return;
   remote.dispose();live=false;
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
 return await remote.flush()&&!remote.dirty()&&!recovery.length;
};
window.closeStudio=()=>{
 live=false;remote?.dispose();recovery=[];book=[];ch=null;analyses=[];
 document.body.replaceChildren();
};
