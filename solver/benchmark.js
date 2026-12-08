const fs=require('fs');
require(__dirname+"/../core.js");require(__dirname+"/../ai.js");
const {Game,AI}=globalThis;
Game.load(JSON.parse(fs.readFileSync(__dirname+"/../values.json"))[0]);
const cards=m=>{const o=[];for(let c=1;c<=10;c++)if(m>>(c-1)&1)o.push(c);return o};
const pick=a=>a[Math.floor(Math.random()*a.length)];
function eqSample(st){ // human plays equilibrium
  const first=st.meFirst; const R=first?Game.raw(st.me,st.ai,st.sMe,st.sAi):Game.raw(st.ai,st.me,st.sAi,st.sMe);
  const acts=first?R.ra:R.ca, p=first?R.x:R.y; let r=Math.random(),k=0;
  for(;k<p.length-1;k++){if(r<p[k])break;r-=p[k];} return {card:acts[k][0],guess:acts[k][1]};
}
const bots={
  seq:st=>{const order=[8,5,9,6,7,10,4,3,2,1];return {card:order.find(c=>st.me>>(c-1)&1),guess:0}},
  low:st=>({card:cards(st.me)[0],guess:Math.random()<0.3?Math.max(...cards(st.ai)):0}),
  high:st=>({card:Math.max(...cards(st.me)),guess:0}),
  rand:st=>({card:pick(cards(st.me)),guess:Math.random()<0.1?pick(cards(st.ai)):0}),
  noGuess610:st=>{const h=cards(st.me).filter(c=>c>=6);return {card:h.length?pick(h):pick(cards(st.me)),guess:0}},
  eq:eqSample,
};
function play(bot,ai,adaptive){
  let me=1023,a=1023,sMe=0,sAi=0,first=Math.random()<.5?'me':'ai',round=0;
  while(sMe<4&&sAi<4&&me){
    const hb=bot({me,ai:a,sMe,sAi,meFirst:first==='me',round});
    const ad=ai.decide({ai:a,me,sAi,sMe,aiFirst:first==='ai',round},adaptive);
    let res=null, hadChoice;
    if(first==='me'){ hadChoice=true; if(hb.guess) res={w:'me',g:hb.guess};
      else if(ad.guess) res={w:'ai',g:ad.guess}; }
    else { if(ad.guess){res={w:'ai',g:ad.guess};hadChoice=false;} else {hadChoice=true; if(hb.guess) res={w:'me',g:hb.guess};} }
    ai.observe({me,ai:a,round,card:hb.card,hadChoice,guess:hadChoice?hb.guess:0});
    let win=null;
    if(res){ const right=res.w==='me'?res.g===ad.card:res.g===hb.card;
      if(res.w==='me'){ if(right){sMe+=2;win='me'}else{sAi++;win='ai'} } else { if(right){sAi+=2;win='ai'}else{sMe++;win='me'} } }
    else { const r=Game.cmp(hb.card,ad.card); if(r>0){sMe++;win='me'} else if(r<0){sAi++;win='ai'} }
    me&=~(1<<(hb.card-1)); a&=~(1<<(ad.card-1)); if(win)first=win; round++;
  }
  ai.endGame();
  return sMe>=4?1:sAi>=4?0:0.5;
}
const N=+process.argv[2]||200;
for(const [name,bot] of Object.entries(bots)){
  const out=[];
  for(const adaptive of [false,true]){ const ai=AI.create(); let w=0; for(let g=0;g<N;g++) w+=play(bot,ai,adaptive); out.push((w/N*100).toFixed(1)); }
  console.log(name.padEnd(11),'human win% vs equilibrium AI',out[0],' vs adaptive AI',out[1]);
}
