'use strict';
const T=16,W=240,H=620,SURF=10,K='mineempire_save',PW=10,PH=14;
const $=i=>document.getElementById(i),cv=$('c'),ctx=cv.getContext('2d');
const ZONES=[['Surface Mine','#3a2a1c','#8b6b47'],['Shallow Caves','#2f2a2a','#7d7468'],['Stone Caverns','#26282e','#6f7480'],['Copper Depths','#2e2019','#8a5a3c'],['Iron Caverns','#22262b','#6a7078'],['Crystal Caves','#1e1b30','#5f5a8a'],['Golden Depths','#2e2810','#8a7a3a'],['Lava Caverns','#351410','#7a3a2a'],['Frozen Underground','#14263a','#7aa0b8'],['Ancient Ruins','#26231a','#8a8160'],['Obsidian Depths','#120d1c','#3d3052'],['Core of the Earth','#3a0a0a','#a03a1a']];
// name,color,price,minDepth,weight,hardness
const O=[null,['Stone','#8a8a8a',1,0,0,1],['Coal','#222',3,0,.06,1.5],['Copper','#d9814a',6,5,.05,2],['Iron','#d0d0e0',10,25,.045,3],['Silver','#f0f4ff',22,50,.035,4],['Gold','#ffd23f',45,80,.03,5],['Amethyst','#b46cf0',80,110,.025,6],['Ruby','#ff3355',140,150,.02,8],['Sapphire','#3a7bff',180,190,.018,9],['Emerald','#2fe07a',230,230,.015,10],['Diamond','#7ff6ff',450,280,.012,14],['Obsidian','#5a3a8a',300,330,.02,18],['Celestial Ore','#ff9cff',1100,400,.008,25],['Void Crystal','#8a4cff',2600,480,.006,35],['Cosmic Core','#ffffff',10000,550,.003,60]];
O[98]=['Treasure Chest','#c8843a',0,0,0,.5];
const RC=p=>p<15?['Common','#ccc']:p<100?['Uncommon','#6f6']:p<300?['Rare','#6af']:p<1500?['Epic','#c6f']:p<5000?['Legendary','#fa3']:['Mythical','#f66'];
const PN=['Wooden','Stone','Copper','Iron','Steel','Gold','Diamond','Crystal','Obsidian','Ruby','Emerald','Laser','Plasma','Quantum','Void','Celestial','Dragon','Galactic','Eternal','Infinity'];
const pPrice=i=>i?Math.round(80*2.15**(i-1)):0,pDmg=i=>5*1.5**i;
const ACH=[['First Block',g=>g.blocks>=1],['1,000 Blocks Mined',g=>g.blocks>=1e3],['Reach 100 m',g=>g.maxD>=100],['Reach 300 m',g=>g.maxD>=300],['Reach 590 m',g=>g.maxD>=590],['First Diamond',g=>g.disc[11]],['Discover Every Mineral',g=>Object.keys(g.disc).length>=15],['Own Every Pickaxe',g=>g.pick>=19]];
const UPS=[['Mining power (+30%)',120],['Bag capacity (+25)',90],['Lucky drops (+5% double)',200]];
const def=()=>({v:1,seed:Math.random()*1e9|0,coins:0,inv:{},disc:{},pick:0,up:{p:0,b:0,l:0},xp:0,blocks:0,maxD:0,earned:0,time:0,x:W/2*T,y:(SURF-2)*T,hp:100,ach:[],mods:{},mute:false});
let vis=new Map(),shake=0,G=def(),running=false,vx=0,vy=0,ground=false,face=1,tgt=null,mt=0,cd=0,tab='shop',sortBy='r',S=3,VW=0,VH=0,AC=null;
const keys={},mouse={x:0,y:0,down:false},cam={x:0,y:0},parts=[],texts=[];
// ---------- world ----------
function hash(x,y,s){let h=(x*374761393+y*668265263+s*2147483647)|0;h=Math.imul(h^(h>>>13),1274126177);return((h^(h>>>16))>>>0)/4294967296}
function vn(x,y){const xi=Math.floor(x),yi=Math.floor(y),fx=x-xi,fy=y-yi,s=t=>t*t*(3-2*t),a=hash(xi,yi,G.seed),b=hash(xi+1,yi,G.seed),c=hash(xi,yi+1,G.seed),d=hash(xi+1,yi+1,G.seed),u=s(fx),v=s(fy);return a+(b-a)*u+(c-a)*v+(a-b-c+d)*u*v}
const Z=d=>Math.min(11,Math.floor(Math.max(0,d)/50));
const cave=(x,y)=>y-SURF>3&&vn(x/7,y/7)>.74;
function gen(x,y){const d=y-SURF;if(d<0)return 0;if(cave(x,y))return d>10&&hash(x,y,G.seed+3)<.02&&!cave(x,y+1)&&y+1<H-1?98:0;if(d>150&&vn(x/5+99,y/5)>.8)return 99;const r=hash(x,y,G.seed+7);let a=0;for(let i=15;i>1;i--)if(d>=O[i][3]){a+=O[i][4]*.5;if(r<a)return i}return 1}
function get(x,y){if(x<0||x>=W||y>=H-1)return -1;if(y<0)return 0;if(G.mods[y*W+x])return 0;return gen(x,y)}
function hit(x,y){for(let tx=Math.floor(x/T);tx<=Math.floor((x+PW-1)/T);tx++)for(let ty=Math.floor(y/T);ty<=Math.floor((y+PH-1)/T);ty++){if(sol(get(tx,ty)))return true}return false}
function lava(){for(let tx=Math.floor(G.x/T);tx<=Math.floor((G.x+PW-1)/T);tx++)for(let ty=Math.floor(G.y/T);ty<=Math.floor((G.y+PH-1)/T);ty++)if(get(tx,ty)===99)return true;return false}
// ---------- helpers ----------
const fmt=n=>n>=1e6?(n/1e6).toFixed(1)+'M':n>=1e4?(n/1e3).toFixed(1)+'k':Math.floor(n);
const cap=()=>50+25*G.up.b,total=()=>Object.values(G.inv).reduce((a,c)=>a+c,0);
const lvl=xp=>Math.floor(Math.sqrt(xp/25))+1,dmg=()=>pDmg(G.pick)*(1+.3*G.up.p);
const mkt=()=>.85+.3*hash(Math.floor(Date.now()/864e5),1,7);
const worth=()=>Math.floor(Object.entries(G.inv).reduce((a,[i,q])=>a+q*O[i][2],0)*mkt());
const depth=()=>Math.max(0,Math.floor((G.y+PH)/T)-SURF+1),atSurf=()=>G.y/T<SURF+2;
function toast(s){const t=$('toast');t.textContent=s;t.style.opacity=1;clearTimeout(t.h);t.h=setTimeout(()=>t.style.opacity=0,1800)}
function snd(f,d=.08,t='square',v=.05){if(G.mute)return;try{AC=AC||new AudioContext();const o=AC.createOscillator(),g=AC.createGain();o.type=t;o.frequency.value=f;g.gain.value=v;o.connect(g);g.connect(AC.destination);o.start();g.gain.exponentialRampToValueAtTime(.0001,AC.currentTime+d);o.stop(AC.currentTime+d)}catch(e){}}
const txt=(x,y,s,c)=>texts.push({x,y,s,c,l:1});
function gainXp(n){const a=lvl(G.xp);G.xp+=n;const b=lvl(G.xp);if(b>a){G.coins+=50*b;toast('LEVEL '+b+'! +'+50*b+' coins');snd(784,.3,'triangle',.08)}}
// ---------- save ----------
function save(msg){try{const s=JSON.stringify(G);JSON.parse(s);localStorage.setItem(K+'_tmp',s);if(localStorage.getItem(K+'_tmp')===s)localStorage.setItem(K,s);localStorage.removeItem(K+'_tmp');if(msg)toast('GAME SAVED')}catch(e){toast('Save failed')}}
function load(s){try{const o=JSON.parse(s);if(!o||o.v!==1||typeof o.seed!=='number'||typeof o.coins!=='number'||typeof o.mods!=='object'||typeof o.inv!=='object'||!(o.pick>=0&&o.pick<20))return null;const g=Object.assign(def(),o);g.up=Object.assign({p:0,b:0,l:0},o.up);return g}catch(e){return null}}
// ---------- gameplay ----------
function breakB(x,y,b){if(b===98){G.mods[y*W+x]=1;tgt=null;const c=Math.floor((30+depth()*3)*(1+Math.random()));G.coins+=c;G.earned+=c;toast('Treasure chest! +'+c+' coins');snd(900,.4,'triangle',.08);for(let i=0;i<14;i++)parts.push({x:x*T+8,y:y*T+8,vx:(Math.random()-.5)*160,vy:-Math.random()*140,l:.8,c:'#ffd23f'});gainXp(10);return}if(total()>=cap()){txt(G.x,G.y-8,'Bag full! Press R','#f55');tgt=null;return}
G.mods[y*W+x]=1;tgt=null;G.blocks++;shake=3;const q=1+(Math.random()<G.up.l*.05?1:0),o=O[b];G.inv[b]=(G.inv[b]||0)+q;
if(!G.disc[b]){G.disc[b]=1;toast('New mineral discovered: '+o[0]+'!');snd(660,.3,'triangle',.08)}
gainXp(1+Math.round(o[2]*.1));for(let i=0;i<8;i++)parts.push({x:x*T+8,y:y*T+8,vx:(Math.random()-.5)*120,vy:-Math.random()*100,l:.6,c:o[1]});
txt(x*T,y*T,'+'+q+' '+o[0],o[1]);snd(b>=7?880:180,.1,b>=7?'triangle':'square')}
function update(dt){
G.time+=dt;cd=Math.max(0,cd-dt);
const ax=((keys.KeyD||keys.ArrowRight)?1:0)-((keys.KeyA||keys.ArrowLeft)?1:0);vx=ax*100;if(ax)face=ax;
if(ground&&(keys.KeyW||keys.Space||keys.ArrowUp))vy=-270;
vy=Math.min(vy+900*dt,500);
const nx=G.x+vx*dt;if(!hit(nx,G.y))G.x=Math.max(0,Math.min(W*T-PW,nx));
const ny=G.y+vy*dt;ground=false;if(!hit(G.x,ny))G.y=ny;else{if(vy>0)ground=true;vy=0}
if(mouse.down){const tx=Math.floor((mouse.x/S+cam.x)/T),ty=Math.floor((mouse.y/S+cam.y)/T),b=get(tx,ty);
if(b>0&&b!==99&&vis.has(ty*W+tx)&&Math.hypot(tx*T+8-(G.x+5),ty*T+8-(G.y+7))<T*4.5){if(!tgt||tgt.x!==tx||tgt.y!==ty)tgt={x:tx,y:ty,p:0};tgt.p+=dmg()*dt;mt+=dt;if(mt>.12){mt=0;snd(110+Math.random()*60,.05,'square',.03)}if(tgt.p>=O[b][5]*10)breakB(tx,ty,b)}else tgt=null}else tgt=null;
if(lava()){G.hp-=35*dt}else if(atSurf())G.hp=Math.min(100,G.hp+10*dt);
if(G.hp<=0){G.hp=100;G.coins=Math.floor(G.coins*.9);G.x=W/2*T;G.y=(SURF-2)*T;vy=0;toast('You burned! Lost 10% coins');snd(80,.5,'sawtooth',.08)}
G.maxD=Math.max(G.maxD,depth());
for(const p of parts){p.x+=p.vx*dt;p.y+=p.vy*dt;p.vy+=400*dt;p.l-=dt}for(const t of texts){t.y-=20*dt;t.l-=dt}
for(let i=parts.length;i--;)if(parts[i].l<=0)parts.splice(i,1);for(let i=texts.length;i--;)if(texts[i].l<=0)texts.splice(i,1);
for(const [i,a] of ACH.entries())if(!G.ach.includes(i)&&a[1](G)){G.ach.push(i);toast('Achievement: '+a[0]);gainXp(50);snd(988,.3,'triangle',.08)}}
function recall(){if(cd>0)return toast('Recall ready in '+Math.ceil(cd)+'s');G.x=W/2*T;G.y=(SURF-2)*T;vy=0;cd=8;save(true)}
// ---------- render ----------
const F=(c,x,y,w,h)=>{ctx.fillStyle=c;ctx.fillRect(x,y,w,h)};
const tc=new Map(),sol=b=>b===-1||(b>0&&b<90),gid=(x,y)=>{const k=y*W+x;let v=tc.get(k);if(v===undefined){v=get(x,y);tc.set(k,v)}return v};
const ZA=['','','','','','#9a8aff','#ffe27a','#ff6a2a','#ffffff','#cdbd8a','#7a5aff','#ff4a1a'];
// line of sight: only air reachable from the player (and the blocks touching it) is visible
function calcVis(){vis.clear();tc.clear();const sx=Math.floor((G.x+5)/T),sy=Math.floor((G.y+7)/T),R=9,q=[[sx,sy]],dd=new Map([[sy*W+sx,0]]);vis.set(sy*W+sx,0);
for(let i=0;i<q.length;i++){const [x,y]=q[i],d=dd.get(y*W+x);for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const nx=x+dx,ny=y+dy;if(nx<0||nx>=W||ny<0||ny>=H)continue;const k=ny*W+nx;if(vis.has(k))continue;
if(sol(gid(nx,ny)))vis.set(k,d+1);else if(d<R&&(dx===0||dy===0)){vis.set(k,d+1);dd.set(k,d+1);q.push([nx,ny])}}}}
function blob(c,x,y,gem,t,i){if(gem){ctx.globalAlpha=.25+.15*Math.sin(t*4+i+x);F(c,x-1,y-1,7,7);ctx.globalAlpha=1;F(c,x+2,y,1,5);F(c,x+1,y+1,3,3);F(c,x,y+2,5,1);F('rgba(255,255,255,.85)',x+1,y+1,1,1);F('rgba(0,0,0,.35)',x+3,y+3,1,1)}else{F('rgba(0,0,0,.4)',x+1,y+1,3,3);F(c,x,y,3,3);F('rgba(255,255,255,.55)',x,y,1,1)}}
function tile(id,x,y,px,py,t){const z=Z(y-SURF);
if(id===99){F('#c2300a',px,py,T,T);for(let i=0;i<4;i++)F(`hsl(${25+Math.sin(t*3+i+x)*15},100%,${55+Math.sin(t*4+y+i*2)*10}%)`,px+((hash(x,y,i)*10)|0)+(i&1)*2,py+((hash(x,y,i+4)*10)|0),5,3);if(gid(x,y-1)!==99)F('#ffd36a',px,py,T,2);return}
F(ZONES[z][2],px,py,T,T);const h=hash(x,y,3);F('rgba(0,0,0,.14)',px,py+7+(h*3|0),T,1);F('rgba(0,0,0,.14)',px+(h*12|0)+2,py,1,7);
for(let i=0;i<3;i++)F(hash(x,y,i)>.5?'rgba(255,255,255,.1)':'rgba(0,0,0,.18)',px+(hash(x,y,i+9)*12|0),py+(hash(x,y,i+5)*12|0),3,2);
if(ZA[z]&&hash(x,y,50)>.7)F(ZA[z],px+(hash(x,y,51)*13|0),py+(hash(x,y,52)*13|0),2,1);
if(id>1)for(let i=0;i<3;i++)blob(O[id][1],px+1+((hash(x,y,i+20)*9)|0),py+1+((hash(x,y,i+30)*9)|0),id>=7,t,i);
if(y===SURF){F('#5cbf4a',px,py,T,4);F('#3d8f34',px,py+4,T,1);for(let i=0;i<3;i++)F('#7fe06a',px+i*5+1,py-1,1,2)}
if(!sol(gid(x,y-1)))F('rgba(255,255,255,.22)',px,py,T,1);F('rgba(0,0,0,.3)',px,py+T-2,T,2);F('rgba(0,0,0,.18)',px+T-1,py,1,T)}
function wall(x,y,px,py){F(ZONES[Z(y-SURF)][2],px,py,T,T);F('rgba(0,0,0,.62)',px,py,T,T);F('rgba(0,0,0,.2)',px+(hash(x,y,60)*12|0),py+(hash(x,y,61)*12|0),3,2);
if(sol(gid(x,y-1))){F('rgba(0,0,0,.5)',px,py,T,3);F('rgba(0,0,0,.25)',px,py+3,T,3)}if(sol(gid(x-1,y)))F('rgba(0,0,0,.35)',px,py,3,T);if(sol(gid(x+1,y)))F('rgba(0,0,0,.35)',px+T-3,py,3,T)}
function chest(px,py,t){F('rgba(0,0,0,.4)',px+1,py+14,14,2);F('#5a3410',px+2,py+7,12,8);F('#8a5a22',px+3,py+8,10,6);F('#ffd23f',px+3,py+10,10,1);F('#ffd23f',px+7,py+9,2,3);F('#444',px+7,py+10,2,1);F(`rgba(255,255,255,${.5+.5*Math.sin(t*5)})`,px+4,py+6,1,1)}
function draw(){
ctx.setTransform(S,0,0,S,0,0);const cx=cam.x+(shake>0?(Math.random()-.5)*shake:0),cy=cam.y+(shake>0?(Math.random()-.5)*shake:0),t=performance.now()/1000;shake=Math.max(0,shake-.4);
F('#000',0,0,VW,VH);const sky=SURF*T-cy;
if(sky>0){const h=Math.min(VH,sky);F('#5ab4ff',0,0,VW,h);F('#8fd0ff',0,h*.55,VW,h*.45);F('#ffe27a',VW-60,12,16,16);F('#fff6c0',VW-58,14,12,12);
for(let i=0;i<5;i++){const a=((i*150-cx*.15+t*4)%(VW+120)+VW+120)%(VW+120)-60,b=14+(i*9)%40;F('#fff',a,b,32,7);F('#fff',a+6,b-4,18,5);F('#dfeaf5',a,b+5,32,2)}
for(let x=0;x<VW;x+=4){const hh=14+Math.sin((x+cx*.3)/22)*6+Math.sin((x+cx*.3)/9)*3;F('#5a9a62',x,sky-hh,4,hh)}
for(let x=Math.floor(cx/T)-2;x<cx/T+VW/T+3;x++)if(x>=0&&x<W&&hash(x,0,5)<.1&&Math.abs(x-W/2-5)>5){const tx=Math.floor(x*T-cx);F('rgba(0,0,0,.25)',tx-2,sky-2,20,3);F('#6b4a2a',tx+6,sky-18,4,18);F('#2f7d3a',tx,sky-32,16,15);F('#3fa04a',tx+2,sky-36,12,7);F('#58c060',tx+3,sky-30,3,3)}}
const x0=Math.floor(cx/T),y0=Math.floor(cy/T);
for(let y=y0;y<=y0+Math.ceil(VH/T)+1;y++)for(let x=x0;x<=x0+Math.ceil(VW/T)+1;x++){if(x<0||x>=W||y<0||y>=H)continue;const v=vis.get(y*W+x);if(v===undefined&&y>SURF+2)continue;const id=gid(x,y);if(id===0&&y<SURF)continue;const px=Math.floor(x*T-cx),py=Math.floor(y*T-cy);
if(id===0||id===98){wall(x,y,px,py);if(id===98)chest(px,py,t)}else tile(id,x,y,px,py,t);
if(y>SURF+2&&id!==99&&v>0)F(`rgba(0,0,0,${Math.min(.8,(v/9)**1.6).toFixed(2)})`,px,py,T,T)}
const hx=Math.floor((W/2+4)*T-cx),hy=Math.floor(SURF*T-cy);F('rgba(0,0,0,.25)',hx+40,hy,12,3);F('#b06a3a',hx,hy-32,40,32);for(let i=1;i<4;i++)F('rgba(0,0,0,.15)',hx,hy-i*8,40,1);F('#a02a2a',hx-4,hy-41,48,10);F('#d04a4a',hx-4,hy-41,48,2);F('#ffd23f',hx+8,hy-39,24,7);ctx.font='7px monospace';ctx.fillStyle='#000';ctx.fillText('SHOP',hx+10,hy-33);F('#4a2a10',hx+26,hy-20,9,20);F('#9fe0ff',hx+5,hy-24,12,10);F('#fff',hx+10,hy-24,1,10);F('#333',hx-14,hy-24,2,24);F('#ffe27a',hx-16,hy-28,6,5);
if(tgt){const b=get(tgt.x,tgt.y);if(b>0&&b!==99){const px=tgt.x*T-cx,py=tgt.y*T-cy,f=Math.min(1,tgt.p/(O[b][5]*10));ctx.strokeStyle='#fff';ctx.strokeRect(px+.5,py+.5,T-1,T-1);F('#000',px,py-5,T,4);F('#ffd23f',px+1,py-4,(T-2)*f,2)}}
const px=Math.floor(G.x-cx),py=Math.floor(G.y-cy),wk=Math.abs(vx)>1&&ground?Math.floor(t*10)%2:0,fr=face>0;
F('rgba(0,0,0,.4)',px-1,py+PH-1,PW+2,2);F('#2b3a8a',px+1+wk,py+11,3,3);F('#2b3a8a',px+6-wk,py+11,3,3);F('#6b4a2a',fr?px-2:px+8,py+5,3,6);F('#3a6bff',px+1,py+5,8,7);F('#6f93ff',px+1,py+5,8,1);F('#caa04a',px+1,py+9,8,1);F('#f1c27d',px+2,py+2,6,4);F('#000',fr?px+6:px+3,py+3,1,1);F('#ffd23f',px+1,py,8,3);F('#fff7b0',fr?px+8:px,py+1,2,2);
if(mouse.down){const a=Math.sin(t*16);F('#caa',px+(fr?PW:-6),py+6+a*3,6,2);F('#aaa',px+(fr?PW+4:-8),py+4+a*3,3,6)}else F('#caa',px+(fr?PW:-4),py+8,4,2);
for(const p of parts)F(p.c,Math.floor(p.x-cx),Math.floor(p.y-cy),2,2);
ctx.font='8px monospace';for(const q of texts){ctx.globalAlpha=Math.max(0,q.l);ctx.fillStyle='#000';ctx.fillText(q.s,q.x-cx+1,q.y-cy+1);ctx.fillStyle=q.c;ctx.fillText(q.s,q.x-cx,q.y-cy)}ctx.globalAlpha=1}
function hud(){const l=lvl(G.xp),b=25*(l-1)**2,n=25*l*l;$('hud').innerHTML=`<b>${fmt(G.coins)} coins</b> · Lv ${l}<div class=b><i style="width:${(G.xp-b)/(n-b)*100}%;background:#6af"></i></div>Depth <b>${depth()} m</b> · ${ZONES[Z(depth())][0]}<div class=b><i style="width:${G.hp}%;background:#e44"></i></div>${PN[G.pick]} Pickaxe · Bag ${total()}/${cap()}${atSurf()&&Math.abs(G.x-(W/2+5)*T)<48?'<br>[E] Shop':''}`}
// ---------- panels ----------
function openP(t){tab=t;$('panel').hidden=false;renderP();save(false)}
function closeP(){$('panel').hidden=true}
function renderP(){const tabs=[['shop','Shop'],['bag','Bag'],['codex','Codex'],['menu','Menu']].map(t=>`<button ${t[0]===tab?'disabled':''} onclick="openP('${t[0]}')">${t[1]}</button>`).join(' ');
let h=`<div class=r><div>${tabs}</div><div><b>${fmt(G.coins)} coins</b> <button onclick="closeP()">X</button></div></div>`;
if(tab==='shop'){h+=`<p>Market today: x${mkt().toFixed(2)}</p>`;if(!atSurf())h+='<p>The shop only trades at the surface. Press R to recall.</p>';else{
h+=`<div class=r><span>Sell everything (${total()} items)</span><button onclick="sellAll()">+${fmt(worth())}</button></div>`;
if(G.pick<19){const n=G.pick+1;h+=`<div class=r><span>${PN[n]} Pickaxe — dmg ${pDmg(n).toFixed(0)}/s</span><button ${G.coins<pPrice(n)?'disabled':''} onclick="buyPick()">${fmt(pPrice(n))}</button></div>`}else h+='<p>All pickaxes owned!</p>';
const ks=['p','b','l'];UPS.forEach((u,i)=>{const n=G.up[ks[i]],c=Math.round(u[1]*1.6**n);h+=`<div class=r><span>${u[0]} — level ${n}</span><button ${G.coins<c?'disabled':''} onclick="buyUp(${i})">${fmt(c)}</button></div>`})}}
if(tab==='bag'){h+=`<div class=r><span>${total()}/${cap()} items</span><span><button onclick="sortBy='r';renderP()">Sort rarity</button> <button onclick="sortBy='q';renderP()">Sort qty</button></span></div>`;
const e=Object.entries(G.inv).filter(a=>a[1]>0).sort((a,b)=>sortBy==='q'?b[1]-a[1]:O[b[0]][2]-O[a[0]][2]);if(!e.length)h+='<p>Empty. Go mine something!</p>';
for(const [i,q] of e){const o=O[i],r=RC(o[2]);h+=`<div class=r><span><i class=sw style="background:${o[1]}"></i>${o[0]} x${q} <small style="color:${r[1]}">${r[0]}</small></span><button ${atSurf()?'':'disabled'} onclick="sell(${i})">Sell ${fmt(Math.floor(o[2]*q*mkt()))}</button></div>`}}
if(tab==='codex'){h+=`<p>Discovered ${Object.keys(G.disc).length}/15 minerals</p>`;for(let i=1;i<16;i++){const o=O[i],f=G.disc[i],r=RC(o[2]);h+=`<div class=r><span><i class=sw style="background:${f?o[1]:'#000'}"></i>${f?o[0]:'???'} ${f?`<small style="color:${r[1]}">${r[0]}</small>`:''}</span><small>${f?`${o[2]} coins · from ${o[3]} m`:'undiscovered'}</small></div>`}}
if(tab==='menu'){h+=`<p>Blocks mined ${fmt(G.blocks)} · Max depth ${G.maxD} m · Level ${lvl(G.xp)} · Playtime ${Math.floor(G.time/60)} min</p><p>Achievements ${G.ach.length}/${ACH.length}: ${ACH.map((a,i)=>G.ach.includes(i)?'✔ '+a[0]:'· '+a[0]).join(' | ')}</p>
<button onclick="save(true)">Save</button> <button onclick="G.mute=!G.mute;renderP()">Sound: ${G.mute?'OFF':'ON'}</button> <button onclick="exp()">Export</button> <button onclick="imp()">Import</button> <button onclick="reset()">Reset</button><textarea id=ex placeholder="Export / import save code here"></textarea>`}
$('panel').innerHTML=h}
function sell(i){const v=Math.floor(O[i][2]*G.inv[i]*mkt());G.coins+=v;G.earned+=v;delete G.inv[i];snd(1000,.1,'triangle');renderP()}
function sellAll(){const v=worth();if(!v)return;G.coins+=v;G.earned+=v;G.inv={};snd(1200,.2,'triangle');save(true);renderP()}
function buyPick(){const n=G.pick+1;if(G.coins>=pPrice(n)){G.coins-=pPrice(n);G.pick=n;snd(700,.3,'triangle');renderP()}}
function buyUp(i){const k=['p','b','l'][i],c=Math.round(UPS[i][1]*1.6**G.up[k]);if(G.coins>=c){G.coins-=c;G.up[k]++;snd(700,.2,'triangle');renderP()}}
function exp(){$('ex').value=btoa(JSON.stringify(G))}
function imp(){try{const g=load(atob($('ex').value.trim()));if(!g)throw 0;G=g;save(true);renderP()}catch(e){toast('Invalid save code')}}
function reset(){if(confirm('Erase ALL progress?')){localStorage.removeItem(K);G=def();save(true);renderP()}}
// ---------- input / boot ----------
function resize(){cv.width=innerWidth;cv.height=innerHeight;S=Math.max(3,Math.round(innerHeight/190));VW=cv.width/S;VH=cv.height/S;ctx.imageSmoothingEnabled=false}
addEventListener('resize',resize);resize();
addEventListener('keydown',e=>{keys[e.code]=true;if(!running)return;if(['Space','ArrowUp','ArrowDown'].includes(e.code))e.preventDefault();
if(e.code==='Escape')$('panel').hidden?openP('menu'):closeP();if(e.code==='KeyI')$('panel').hidden?openP('bag'):closeP();
if(e.code==='KeyE'&&atSurf()&&Math.abs(G.x-(W/2+5)*T)<48)openP('shop');if(e.code==='KeyR'&&$('panel').hidden)recall()});
addEventListener('keyup',e=>keys[e.code]=false);
cv.addEventListener('mousemove',e=>{mouse.x=e.offsetX;mouse.y=e.offsetY});
cv.addEventListener('mousedown',e=>{mouse.x=e.offsetX;mouse.y=e.offsetY;mouse.down=true});
addEventListener('mouseup',()=>mouse.down=false);cv.addEventListener('contextmenu',e=>e.preventDefault());
function start(){$('start').hidden=true;running=true;snd(440,.2)}
$('play').onclick=()=>{if(localStorage.getItem(K)&&!confirm('This replaces your current save. Continue?'))return;G=def();save(false);start()};
$('cont').onclick=()=>{const g=load(localStorage.getItem(K)||'');if(g){G=g;start()}else toast('No valid save found')};
setInterval(()=>running&&save(true),30000);setInterval(hud,150);
addEventListener('beforeunload',()=>running&&save(false));
let last=0;function frame(t){const dt=Math.min(.05,(t-last)/1000||0);last=t;try{cam.x=Math.max(0,Math.min(W*T-VW,G.x-VW/2));cam.y=Math.max(-80,Math.min(H*T-VH,G.y-VH/2));calcVis();if(running&&$('panel').hidden)update(dt);draw()}catch(e){console.error(e)}requestAnimationFrame(frame)}
requestAnimationFrame(frame);
