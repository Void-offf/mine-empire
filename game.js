'use strict';
const T=16,W=240,H=620,SURF=10,K='mineempire_save',PW=10,PH=14;
const $=i=>document.getElementById(i),cv=$('c'),ctx=cv.getContext('2d');
const ZONES=[['Surface Mine','#3a2a1c','#8b6b47'],['Shallow Caves','#2f2a2a','#7d7468'],['Stone Caverns','#26282e','#6f7480'],['Copper Depths','#2e2019','#8a5a3c'],['Iron Caverns','#22262b','#6a7078'],['Crystal Caves','#1e1b30','#5f5a8a'],['Golden Depths','#2e2810','#8a7a3a'],['Lava Caverns','#351410','#7a3a2a'],['Frozen Underground','#14263a','#7aa0b8'],['Ancient Ruins','#26231a','#8a8160'],['Obsidian Depths','#120d1c','#3d3052'],['Core of the Earth','#3a0a0a','#a03a1a']];
// name,color,price,minDepth,weight,hardness
const O=[null,['Stone','#8a8a8a',1,0,0,1],['Coal','#222',3,0,.06,1.5],['Copper','#d9814a',6,5,.05,2],['Iron','#d0d0e0',10,25,.045,3],['Silver','#f0f4ff',22,50,.035,4],['Gold','#ffd23f',45,80,.03,5],['Amethyst','#b46cf0',80,110,.025,6],['Ruby','#ff3355',140,150,.02,8],['Sapphire','#3a7bff',180,190,.018,9],['Emerald','#2fe07a',230,230,.015,10],['Diamond','#7ff6ff',450,280,.012,14],['Obsidian','#5a3a8a',300,330,.02,18],['Celestial Ore','#ff9cff',1100,400,.008,25],['Void Crystal','#8a4cff',2600,480,.006,35],['Cosmic Core','#ffffff',10000,550,.003,60]];
O[92]=['Meteorite','#ff7a3a',150,0,0,4];O[95]=['Crafting Table','#b07a3a',10,0,0,1.5];O[16]=['Dirt','#8a5632',1,0,0,.8];O[17]=['Planks','#b98b4e',2,0,0,1.5];O[93]=['Leaves','#3fa04a',0,0,0,.3];O[94]=['Wood','#8a5a2a',3,0,0,1.2];
O[98]=['Treasure Chest','#c8843a',0,0,0,.5];O[97]=['Ladder','#a8743a',0,0,0,.1];O[96]=['Torch','#ffb84a',0,0,0,.1];
const RC=p=>p<15?['Common','#ccc']:p<100?['Uncommon','#6f6']:p<300?['Rare','#6af']:p<1500?['Epic','#c6f']:p<5000?['Legendary','#fa3']:['Mythical','#f66'];
const PN=['Wooden','Stone','Copper','Iron','Steel','Gold','Diamond','Crystal','Obsidian','Ruby','Emerald','Laser','Plasma','Quantum','Void','Celestial','Dragon','Galactic','Eternal','Infinity'];
const pPrice=i=>i?Math.round(80*2.15**(i-1)):0,pDmg=i=>5*1.5**i;
const ACH=[['First Block',g=>g.blocks>=1],['1,000 Blocks Mined',g=>g.blocks>=1e3],['Reach 100 m',g=>g.maxD>=100],['Reach 300 m',g=>g.maxD>=300],['Reach 590 m',g=>g.maxD>=590],['First Diamond',g=>g.disc[11]],['Discover Every Mineral',g=>[...Array(15).keys()].every(i=>g.disc[i+1])],['Own Every Pickaxe',g=>g.pick>=19],['Bat Hunter (25 kills)',g=>g.kills>=25],['Drill Operator',g=>g.mach>=1],['Best Friend (own a pet)',g=>g.pets.length>0],['Rich (10,000 coins earned)',g=>g.earned>=1e4]];
const UPS=[['Mining power (+30%)',120],['Bag capacity (+25)',90],['Lucky drops (+5% double)',200]];
let vol={m:.5,s:.7};try{Object.assign(vol,JSON.parse(localStorage.getItem('mineempire_settings')))}catch(e){}
const def=()=>({v:1,seed:Math.random()*1e9|0,coins:0,inv:{},disc:{},pick:0,up:{p:0,b:0,l:0},xp:0,blocks:0,maxD:0,earned:0,time:0,x:W/2*T,y:(SURF-2)*T,hp:100,ach:[],mods:{},mute:false,items:{ladder:5,torch:5},mach:0,prod:0,pets:[],pet:0,kills:0});
let vis=new Map(),lit=new Map(),warm=new Map(),TL=[],tlm=null,sel=0,blk=0,seen=new Set(),sun=1,ph=0,ptimer=0,evT=60,mev=0,wet=false,rain=0,pet={x:0,y:0},mets=[],shake=0,G=def(),running=false,vx=0,vy=0,ground=false,face=1,tgt=null,mt=0,cd=0,tab='shop',sortBy='r',S=3,VW=0,VH=0,AC=null;
const keys={},mouse={x:0,y:0,down:false},cam={x:0,y:0},parts=[],texts=[];
// ---------- world ----------
function hash(x,y,s){let h=(x*374761393+y*668265263+s*2147483647)|0;h=Math.imul(h^(h>>>13),1274126177);return((h^(h>>>16))>>>0)/4294967296}
function vn(x,y){const xi=Math.floor(x),yi=Math.floor(y),fx=x-xi,fy=y-yi,s=t=>t*t*(3-2*t),a=hash(xi,yi,G.seed),b=hash(xi+1,yi,G.seed),c=hash(xi,yi+1,G.seed),d=hash(xi+1,yi+1,G.seed),u=s(fx),v=s(fy);return a+(b-a)*u+(c-a)*v+(a-b-c+d)*u*v}
const Z=d=>Math.min(11,Math.floor(Math.max(0,d)/50));
const cave=(x,y)=>y-SURF>3&&vn(x/7,y/7)>.74;
const lake=d=>{const j=Math.floor(d/40),lv=j*40+39-Math.floor(hash(j,0,G.seed+11)*25);return hash(j,0,G.seed+12)<.65&&d>=lv};
const tree=x=>x>=0&&x<W&&hash(x,0,5)<.14&&Math.abs(x-W/2-5)>6&&hash(x-1,0,5)>=.14&&hash(x+1,0,5)>=.14&&hash(x-2,0,5)>=.14&&hash(x+2,0,5)>=.14;
function gen(x,y){const d=y-SURF;if(d<0){if(d===-1&&x===W/2+14)return 95;for(let dx=-1;dx<=1;dx++)if(tree(x+dx)){if(dx===0&&d>=-3)return 94;if(d===-4||(d===-3&&dx!==0)||(d===-5&&dx===0))return 93}return 0}if(cave(x,y)){if(d>12&&lake(d))return d>150?99:91;return d>10&&hash(x,y,G.seed+3)<.02&&!cave(x,y+1)&&y+1<H-1?98:0}if(d>150&&vn(x/5+99,y/5)>.8)return 99;const r=hash(x,y,G.seed+7);let a=0;for(let i=15;i>1;i--)if(d>=O[i][3]){a+=O[i][4]*.5;if(r<a)return i}return d<4+(hash(x,y,9)*3|0)?16:1}
function get(x,y){if(x<0||x>=W||y>=H-1)return -1;if(y<0)return 0;const m=G.mods[y*W+x];if(m)return m===1?0:m>=1000?m-1000:m;return gen(x,y)}
function hit(x,y){for(let tx=Math.floor(x/T);tx<=Math.floor((x+PW-1)/T);tx++)for(let ty=Math.floor(y/T);ty<=Math.floor((y+PH-1)/T);ty++){if(sol(get(tx,ty)))return true}return false}
function lava(){for(let tx=Math.floor(G.x/T);tx<=Math.floor((G.x+PW-1)/T);tx++)for(let ty=Math.floor(G.y/T);ty<=Math.floor((G.y+PH-1)/T);ty++)if(get(tx,ty)===99)return true;return false}
// ---------- helpers ----------
const fmt=n=>n>=1e6?(n/1e6).toFixed(1)+'M':n>=1e4?(n/1e3).toFixed(1)+'k':Math.floor(n);
const cap=()=>50+25*G.up.b,total=()=>Object.values(G.inv).reduce((a,c)=>a+c,0);
const lvl=xp=>Math.floor(Math.sqrt(xp/25))+1,dmg=()=>pDmg(G.pick)*(1+.3*G.up.p)*(G.pet===1?1.25:1);
const mkt=()=>(G.pet===3?1.15:1)*(.85+.3*hash(Math.floor(Date.now()/864e5),1,7));
const worth=()=>Math.floor(Object.entries(G.inv).reduce((a,[i,q])=>a+q*O[i][2],0)*mkt());
const depth=()=>Math.max(0,Math.floor((G.y+PH)/T)-SURF+1),atSurf=()=>G.y/T<SURF+2;
function toast(s){const t=$('toast');t.textContent=s;t.style.opacity=1;clearTimeout(t.h);t.h=setTimeout(()=>t.style.opacity=0,1800)}
function snd(f,d=.08,t='square',v=.05){if(G.mute)return;try{AC=AC||new AudioContext();const o=AC.createOscillator(),g=AC.createGain();o.type=t;o.frequency.value=f;g.gain.value=Math.max(.0002,v*vol.s);o.connect(g);g.connect(AC.destination);o.start();g.gain.exponentialRampToValueAtTime(.0001,AC.currentTime+d);o.stop(AC.currentTime+d)}catch(e){}}
const txt=(x,y,s,c)=>texts.push({x,y,s,c,l:1});
function gainXp(n){const a=lvl(G.xp);G.xp+=n;const b=lvl(G.xp);if(b>a){G.coins+=50*b;toast('LEVEL '+b+'! +'+50*b+' coins');snd(784,.3,'triangle',.08)}}
// ---------- save ----------
function save(msg){try{G.ts=Date.now();const s=JSON.stringify(G);JSON.parse(s);localStorage.setItem(K+'_tmp',s);if(localStorage.getItem(K+'_tmp')===s)localStorage.setItem(K,s);localStorage.removeItem(K+'_tmp');if(msg)toast('GAME SAVED')}catch(e){toast('Save failed')}}
function load(s){try{const o=JSON.parse(s);if(!o||o.v!==1||typeof o.seed!=='number'||typeof o.coins!=='number'||typeof o.mods!=='object'||typeof o.inv!=='object'||!(o.pick>=0&&o.pick<20))return null;const g=Object.assign(def(),o);g.up=Object.assign({p:0,b:0,l:0},o.up);g.items=Object.assign({ladder:5,torch:5},o.items);return g}catch(e){return null}}
// ---------- gameplay ----------
function breakB(x,y,b){if(b===93){G.mods[y*W+x]=1;tgt=null;for(let i=0;i<5;i++)parts.push({x:x*T+8,y:y*T+8,vx:(Math.random()-.5)*80,vy:-Math.random()*60,l:.5,c:'#3fa04a'});snd(220,.05);return}if(b===96||b===97){G.mods[y*W+x]=1;tgt=null;G.items[b===96?'torch':'ladder']++;tlm=null;tc.delete(y*W+x);snd(300,.05);return}if(b===98){G.mods[y*W+x]=1;tgt=null;const c=Math.floor((30+depth()*3)*(1+Math.random()));G.coins+=c;G.earned+=c;toast('Treasure chest! +'+c+' coins');snd(900,.4,'triangle',.08);for(let i=0;i<14;i++)parts.push({x:x*T+8,y:y*T+8,vx:(Math.random()-.5)*160,vy:-Math.random()*140,l:.8,c:'#ffd23f'});gainXp(10);return}if(total()>=cap()){txt(G.x,G.y-8,'Bag full! Press R','#f55');tgt=null;return}
const pl=G.mods[y*W+x]>=1000;G.mods[y*W+x]=1;tgt=null;if(!pl)G.blocks++;shake=3;const q=1+(Math.random()<G.up.l*.05?1:0),o=O[b];G.inv[b]=(G.inv[b]||0)+q;
if(!G.disc[b]){G.disc[b]=1;if(b<16){toast('New mineral discovered: '+o[0]+'!');snd(660,.3,'triangle',.08)}}
if(!pl)gainXp(1+Math.round(o[2]*.1));for(let i=0;i<8;i++)parts.push({x:x*T+8,y:y*T+8,vx:(Math.random()-.5)*120,vy:-Math.random()*100,l:.6,c:o[1]});
txt(x*T,y*T,'+'+q+' '+o[0],o[1]);snd(b>=7?880:180,.1,b>=7?'triangle':'square')}
function update(dt){
G.time+=dt;cd=Math.max(0,cd-dt);
const ax=((keys.KeyD||keys.ArrowRight)?1:0)-((keys.KeyA||keys.ArrowLeft)?1:0);vx=ax*100;if(ax)face=ax;
const up=keys.KeyW||keys.ArrowUp||keys.Space,dn=keys.KeyS||keys.ArrowDown;const cb=get(Math.floor((G.x+5)/T),Math.floor((G.y+8)/T));wet=cb===91;if(cb===97)vy=up?-90:dn?90:0;else if(wet){vx*=.6;vy=Math.max(-70,Math.min(vy+(up?-500:250)*dt,50))}else{if(ground&&up)vy=-270;vy=Math.min(vy+900*dt,500)}
const nx=G.x+vx*dt;if(!hit(nx,G.y))G.x=Math.max(0,Math.min(W*T-PW,nx));
const ny=G.y+vy*dt;ground=false;if(!hit(G.x,ny))G.y=ny;else{if(vy>380&&!wet)G.hp-=(vy-380)/6;if(vy>0)ground=true;vy=0}
if(mouse.down){const tx=Math.floor((mouse.x/S+cam.x)/T),ty=Math.floor((mouse.y/S+cam.y)/T),b=get(tx,ty);
if(b>0&&b!==99&&b!==91&&vis.has(ty*W+tx)&&Math.hypot(tx*T+8-(G.x+5),ty*T+8-(G.y+7))<T*4.5){if(!tgt||tgt.x!==tx||tgt.y!==ty)tgt={x:tx,y:ty,p:0};tgt.p+=dmg()*dt;mt+=dt;if(mt>.12){mt=0;snd(110+Math.random()*60,.05,'square',.03)}if(tgt.p>=O[b][5]*10)breakB(tx,ty,b)}else tgt=null}else tgt=null;
if(lava()){G.hp-=35*dt}else G.hp=Math.min(100,G.hp+(atSurf()?10:.8)*dt);
if(G.hp<=0){G.hp=100;G.coins=Math.floor(G.coins*.9);G.x=W/2*T;G.y=(SURF-2)*T;vy=0;bats.length=0;toast('You died! Lost 10% coins');snd(80,.5,'sawtooth',.08)}
G.maxD=Math.max(G.maxD,depth());if(TL.length&&Math.random()<.3){const k=TL[Math.random()*TL.length|0],tx=k%W,ty=(k-tx)/W;if(Math.abs(tx*T-G.x)<200&&Math.abs(ty*T-G.y)<150)parts.push({x:tx*T+8,y:ty*T+4,vx:(Math.random()-.5)*10,vy:-25-Math.random()*20,g:-10,l:.9,c:Math.random()<.5?'#ffb84a':'#ff6a1a'})}
for(const p of parts){p.x+=p.vx*dt;p.y+=p.vy*dt;p.vy+=(p.g===undefined?400:p.g)*dt;p.l-=dt}for(const t of texts){t.y-=20*dt;t.l-=dt}
for(let i=parts.length;i--;)if(parts[i].l<=0)parts.splice(i,1);for(let i=texts.length;i--;)if(texts[i].l<=0)texts.splice(i,1);
for(const [i,a] of ACH.entries())if(!G.ach.includes(i)&&a[1](G)){G.ach.push(i);toast('Achievement: '+a[0]);gainXp(50);snd(988,.3,'triangle',.08)}
step2(dt)}
function recall(){if(cd>0)return toast('Recall ready in '+Math.ceil(cd)+'s');G.x=W/2*T;G.y=(SURF-2)*T;vy=0;cd=8;save(true)}
// ---------- render ----------
const F=(c,x,y,w,h)=>{ctx.fillStyle=c;ctx.fillRect(x,y,w,h)};
const tc=new Map(),sol=b=>b===-1||(b>0&&b<90)||b===92,gid=(x,y)=>{const k=y*W+x;let v=tc.get(k);if(v===undefined){v=get(x,y);tc.set(k,v)}return v};
const ZA=['','','','','','#9a8aff','#ffe27a','#ff6a2a','#ffffff','#cdbd8a','#7a5aff','#ff4a1a'];
// line of sight: only air reachable from the player (and the blocks touching it) is visible
function calcVis(){ph=(G.time/240)%1;sun=Math.max(0,Math.min(1,.5+.8*Math.sin(ph*6.2832)));vis.clear();tc.clear();if(tlm!==G.mods){tlm=G.mods;TL=[];for(const k in G.mods)if(G.mods[k]===96)TL.push(+k)}const sx=Math.floor((G.x+5)/T),sy=Math.floor((G.y+7)/T),R=12,q=[[sx,sy]],dd=new Map([[sy*W+sx,0]]);vis.set(sy*W+sx,0);
for(let i=0;i<q.length;i++){const [x,y]=q[i],d=dd.get(y*W+x);for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){const nx=x+dx,ny=y+dy;if(nx<0||nx>=W||ny<0||ny>=H)continue;const k=ny*W+nx;if(vis.has(k))continue;
if(sol(gid(nx,ny)))vis.set(k,d+1);else if(d<R&&(dx===0||dy===0)){vis.set(k,d+1);dd.set(k,d+1);q.push([nx,ny])}}}
for(const k of vis.keys())seen.add(k);lit.clear();warm.clear();const lr=Math.max(5,10-depth()/80)+(G.pet===2?3:0),fl=.93+.07*Math.sin(performance.now()/90);for(const [k,v] of vis)lit.set(k,Math.max(0,1-v/lr)*fl);
for(const k of TL){const tx=k%W,ty=(k-tx)/W;if(Math.abs(tx-sx)>16||Math.abs(ty-sy)>13)continue;const f2=.88+.12*Math.sin(performance.now()/70+k);spread(tx,ty,8,(x,y,d)=>{const L=(1-d/9)*f2,kk=y*W+x;if(L>(lit.get(kk)||0))lit.set(kk,L);if(L>(warm.get(kk)||0))warm.set(kk,L)})}}
function spread(sx,sy,R,f){const q=[[sx,sy,0]],seen=new Set([sy*W+sx]);for(let i=0;i<q.length;i++){const [x,y,d]=q[i];f(x,y,d);if(d>=R)continue;for(const [dx,dy] of [[1,0],[-1,0],[0,1],[0,-1]]){const nx=x+dx,ny=y+dy;if(nx<0||nx>=W||ny<0||ny>=H)continue;const k=ny*W+nx;if(seen.has(k))continue;seen.add(k);if(sol(gid(nx,ny)))f(nx,ny,d+1);else q.push([nx,ny,d+1])}}}
function treeTile(id,px,py){if(id===94){F('#5a3a1a',px+4,py,8,T);F('#7a5230',px+4,py,2,T);F('#3a2410',px+11,py,1,T);F('rgba(0,0,0,.25)',px+7,py+4,2,1);F('rgba(0,0,0,.25)',px+6,py+11,3,1)}else{F('#1f5a2a',px+2,py+10,12,4);F('#2f7d3a',px+1,py+2,14,11);F('#3fa04a',px+3,py+1,10,5);F('#58c060',px+4,py+3,3,2);F('#58c060',px+10,py+6,2,2)}}
function ladder(px,py){F('#6b4210',px+2,py,3,T);F('#6b4210',px+11,py,3,T);F('#a8743a',px+2,py,1,T);F('#a8743a',px+11,py,1,T);for(let i=0;i<4;i++){F('#c8924a',px+3,py+2+i*4,9,2);F('rgba(0,0,0,.3)',px+3,py+4+i*4,9,1)}}
function torchSprite(px,py,t,x){const f=Math.sin(t*14+x)>0?1:0;F('#4a2a10',px+7,py+7,2,8);F('#8a5a2a',px+7,py+7,1,8);F('#ff6a1a',px+5,py+2+f,6,6);F('#ffb84a',px+6,py+3+f,4,4);F('#fff2a0',px+7,py+4+f,2,2)}
const lc=document.createElement('canvas'),wc=document.createElement('canvas'),lx=lc.getContext('2d'),wx=wc.getContext('2d');
// smooth per-tile light map: black darkness layer + warm torch glow, upscaled with bilinear filtering
function lightPass(x0,y0,cx,cy){const w=Math.ceil(VW/T)+3,h=Math.ceil(VH/T)+3;lc.width=wc.width=w;lc.height=wc.height=h;const a=lx.createImageData(w,h),b=wx.createImageData(w,h);
for(let j=0;j<h;j++)for(let i=0;i<w;i++){const x=x0+i-1,y=y0+j-1,k=y*W+x,p=(j*w+i)*4;let al=0,wm=0;
{const v=vis.get(k),lt=lit.get(k)||0;wm=warm.get(k)||0;if(y>SURF+2){if(v===undefined)al=1;else{const L=Math.max(lt,Math.max(0,1-(y-SURF-2)/5)*sun);al=Math.min(.96,(1-L)**1.3*.93+.03)}}else if(y>=SURF||gid(x,y)!==0)al=(1-sun)*.8*(1-Math.min(1,lt*1.3))}
a.data[p]=4;a.data[p+1]=2;a.data[p+2]=12;a.data[p+3]=al*255;b.data[p]=255;b.data[p+1]=140;b.data[p+2]=40;b.data[p+3]=wm*95}
lx.putImageData(a,0,0);wx.putImageData(b,0,0);const ox=(x0-1)*T-cx,oy=(y0-1)*T-cy;ctx.imageSmoothingEnabled=true;ctx.drawImage(lc,ox,oy,w*T,h*T);ctx.globalCompositeOperation='lighter';ctx.drawImage(wc,ox,oy,w*T,h*T);ctx.globalCompositeOperation='source-over';ctx.imageSmoothingEnabled=false}
function placeable(){return Object.keys(G.inv).filter(k=>G.inv[k]>0&&(+k<90||+k===95||+k===92))}
function nextBlk(){const l=placeable();if(l.length)blk=+l[(l.indexOf(String(blk))+1)%l.length]}
function craft(){const n=G.inv[94]||0;if(!n)return;delete G.inv[94];G.inv[17]=(G.inv[17]||0)+n*2;snd(500,.1,'triangle');renderP()}
function place(){const tx=Math.floor((mouse.x/S+cam.x)/T),ty=Math.floor((mouse.y/S+cam.y)/T),k=ty*W+tx;if(sel<1||Math.hypot(tx*T+8-(G.x+5),ty*T+8-(G.y+7))>T*5||get(tx,ty)!==0||ty<SURF-8)return;if(ty>SURF+2&&!vis.has(k))return;
if(sel===3){if(!blk||!(G.inv[blk]>0))return;const pv=G.mods[k];G.mods[k]=1000+blk;if(hit(G.x,G.y)){if(pv===undefined)delete G.mods[k];else G.mods[k]=pv;return}G.inv[blk]--;if(!G.inv[blk])delete G.inv[blk];tc.delete(k);snd(160,.06,'square');return}
const n=sel===1?'ladder':'torch';if(G.items[n]<1)return;G.mods[k]=sel===1?97:96;G.items[n]--;tlm=null;tc.delete(k);snd(260,.06,'triangle')}
function buyItem(k,n,c){if(G.coins>=c){G.coins-=c;G.items[k]+=n;snd(700,.15,'triangle');renderP()}}
const hb=document.createElement('div');hb.id='hotbar';document.body.appendChild(hb);
function hotbar(){const l=placeable();if(!(G.inv[blk]>0))blk=l.length?+l[0]:0;const s=[['⛏',PN[G.pick]],['🪜','Ladder x'+G.items.ladder],['🔦','Torch x'+G.items.torch],blk?[`<b style="color:${O[blk][1]}">■</b>`,O[blk][0]+' x'+G.inv[blk]]:['■','No blocks']];hb.innerHTML=s.map((v,i)=>`<div class="sl${i===sel?' on':''}"><small>${i+1}</small><span>${v[0]}</span><em>${v[1]}</em></div>`).join('')}
const mix=(a,b,t)=>{const p=h=>[1,3,5].map(i=>parseInt(h.slice(i,i+2),16)),x=p(a),y=p(b);return`rgb(${x.map((v,i)=>Math.round(v+(y[i]-v)*t))})`};
function waterTile(x,y,px,py,t){F('rgba(30,100,220,.6)',px,py,T,T);if(gid(x,y-1)!==91)F('rgba(190,230,255,.8)',px,py+Math.round(Math.sin(t*2+x)),T,2);else F('rgba(255,255,255,.08)',px+((x*7+Math.floor(t*3))%12),py+4,2,1)}
function tableSprite(px,py){F('rgba(0,0,0,.35)',px+1,py+14,14,2);F('#6b4210',px+2,py+8,2,7);F('#6b4210',px+12,py+8,2,7);F('#b07a3a',px,py+5,16,4);F('#d49a52',px,py+5,16,1);F('#8a5a22',px+3,py+9,10,1);F('#ccc',px+10,py+2,3,3)}
const nearTable=()=>{const px=Math.floor((G.x+5)/T),py=Math.floor((G.y+7)/T);for(let dy=-2;dy<=2;dy++)for(let dx=-3;dx<=3;dx++)if(get(px+dx,py+dy)===95)return true;return false};
// ---- crafting & automation ----
const REC=[['Ladders x6',{17:3},()=>G.items.ladder+=6],['Torches x8',{2:1,94:1},()=>G.items.torch+=8],['Planks x4',{94:2},()=>G.inv[17]=(G.inv[17]||0)+4],['Crafting Table',{17:4},()=>G.inv[95]=(G.inv[95]||0)+1],['Auto Drill',null,()=>G.mach++]];
const dcost=()=>{const m=G.mach+1;return{4:6*m,3:6*m,2:10*m}},canC=c=>Object.entries(c).every(([i,q])=>(G.inv[i]||0)>=q),dc=()=>Math.round(600*1.8**G.mach);
function craftIt(i){const r=REC[i],c=r[1]||dcost();if(!canC(c))return;for(const k in c){G.inv[k]-=c[k];if(!G.inv[k])delete G.inv[k]}r[2]();snd(600,.15,'triangle');renderP()}
function craftHTML(){if(!nearTable())return'<p>Stand next to a Crafting Table and press E. There is one on the surface, right of the shop.</p>';return`<p>Drills: ${G.mach} · items produced: ${G.prod}</p>`+REC.map((r,i)=>{const c=r[1]||dcost();return`<div class=r><span>${r[0]} — ${Object.entries(c).map(([k,q])=>q+' '+O[k][0]).join(', ')}</span><button ${canC(c)?'':'disabled'} onclick="craftIt(${i})">Craft</button></div>`}).join('')}
const drillHTML=()=>`<div class=r><span>Auto Drill (own ${G.mach}, ~${(G.mach*7.5).toFixed(0)} items/min)</span><button ${G.coins<dc()?'disabled':''} onclick="buyDrill()">${fmt(dc())}</button></div>`;
function buyDrill(){if(G.coins>=dc()){G.coins-=dc();G.mach++;snd(700,.2,'triangle');renderP()}}
function rollOre(){let a=[],tw=0;for(let i=2;i<16;i++)if(O[i][3]<=G.maxD*.7){a.push(i);tw+=O[i][4]}let r=Math.random()*(tw+.3),id=1;for(const i of a){r-=O[i][4];if(r<0){id=i;break}}return id}
function produce(n){for(let i=0;i<n;i++){if(total()>=cap())return;const id=rollOre();G.inv[id]=(G.inv[id]||0)+1;G.prod++;if(!G.disc[id])G.disc[id]=1}}
// ---- random events + drills ----
function step2(dt){step3(dt);stepMets(dt);rainStep(dt);if(G.mach){ptimer+=dt*G.mach;if(ptimer>=8){ptimer-=8;produce(1)}}
evT-=dt;if(mev>0){mev-=dt;if(Math.random()<dt*1.2){const x=Math.floor(G.x/T)+Math.floor(Math.random()*29)-14;if(x>=0&&x<W){const y0=SURF*T-300,tt=((SURF-1)*T+4-y0)/260;mets.push({x:x*T+8+70*tt,y:y0,vx:-70,vy:260,tx:x})}}}
if(evT<=0){evT=90+Math.random()*90;const r=Math.random(),px=Math.floor(G.x/T),py=Math.floor(G.y/T),d=depth();
if(r<.34){mev=20;toast('Meteor shower! Meteorites are landing on the surface above you');snd(120,.8,'sawtooth',.06)}
else if(r<.67&&d>15){let id=2;for(let i=2;i<16;i++)if(O[i][3]<=d+30)id=i;for(let n=0;n<40;n++){const x=px+Math.floor(Math.random()*13)-6,y=py+Math.floor(Math.random()*13)-6;if(get(x,y)===1){G.mods[y*W+x]=id;tc.delete(y*W+x)}}toast('A rich '+O[id][0]+' vein formed nearby!');snd(880,.4,'triangle',.08)}
else if(d>15){let c=0;for(let n=0;n<60&&c<3;n++){const x=px+Math.floor(Math.random()*21)-10,y=py+Math.floor(Math.random()*15)-7;if(get(x,y)===0&&y>SURF+2&&sol(get(x,y+1))){G.mods[y*W+x]=98;tc.delete(y*W+x);c++}}toast('Treasure chests appeared nearby!');snd(700,.4,'triangle',.08)}}}
// ---- minimap + depth gauge ----
const mm=document.createElement('canvas');mm.id='mm';mm.width=130;mm.height=120;document.body.appendChild(mm);
function minimap(){const c=mm.getContext('2d'),px=Math.floor(G.x/T),py=Math.floor(G.y/T);c.fillStyle='#000';c.fillRect(0,0,130,120);
for(let j=-30;j<30;j++)for(let i=-30;i<30;i++){const x=px+i,y=py+j;if(x<0||x>=W||y<0||y>=H)continue;let col=null;if(y<SURF)col=y>=SURF-8?'#5ab4ff':null;else if(seen.has(y*W+x)){const b=get(x,y);col=b===0?'#1a1410':b===91?'#2a6ad0':b===99?'#ff5a1a':b===98?'#ffd23f':b>=95&&b<98?'#a07a3a':b>1&&b<16?O[b][1]:b===16?'#7a4a2a':b===92?'#ff7a3a':'#666'}if(col){c.fillStyle=col;c.fillRect((i+30)*2,(j+30)*2,2,2)}}
for(let z=0;z<12;z++){c.fillStyle=ZONES[z][2];c.fillRect(122,z*10,8,10)}c.fillStyle='#fff';c.fillRect(120,Math.min(118,depth()/5),10,2);c.fillStyle=Date.now()%600<300?'#fff':'#f33';c.fillRect(59,59,3,3);c.strokeStyle='#ffd23f';c.strokeRect(.5,.5,129,119)}
// ---- procedural music + ambience ----
let beat=0,wg=null;
function music(){if(!running||G.mute)return;try{const A=AC=AC||new AudioContext();if(A.state==='suspended')A.resume();const d=depth(),z=Z(d),su=d<2,sc=su?[0,2,4,7,9]:[0,3,5,7,10],root=su?196:[110,98,92,87,82,104,116,73,123,87,65,55][z];beat++;
if(!wg){const b=A.createBuffer(1,A.sampleRate*2,A.sampleRate),a=b.getChannelData(0);for(let i=0;i<a.length;i++)a[i]=Math.random()*2-1;const s=A.createBufferSource();s.buffer=b;s.loop=true;const f=A.createBiquadFilter();f.type='lowpass';f.frequency.value=500;wg=A.createGain();wg.gain.value=0;s.connect(f);f.connect(wg);wg.connect(A.destination);s.start()}
wg.gain.value=(su?(.05*(.4+.6*sun)+(rain>0?.04:0)):z>=7?.035:0)*vol.s;
const tone=(f,dur,v,ty)=>{const o=A.createOscillator(),g=A.createGain();o.type=ty;o.frequency.value=f;g.gain.value=Math.max(.0002,v*vol.m);o.connect(g);g.connect(A.destination);o.start();g.gain.exponentialRampToValueAtTime(.0001,A.currentTime+dur);o.stop(A.currentTime+dur)};
if(vol.m>0){if(beat%8===1)tone(root/2,3.5,.07,'sine');if(Math.random()<.45)tone(root*2**(sc[Math.random()*5|0]/12)*(Math.random()<.3?2:1),su?1.2:2,su?.04:.03,su?'triangle':'sine')}
if(!su&&Math.random()<.2)snd(1500+Math.random()*900,.15,'sine',.03)}catch(e){}}
function setHTML(){return`<p><label><input type=checkbox ${vol.p===false?'':'checked'} onchange="vol.p=this.checked;saveSet()"> Particles</label></p><p>Music <input type=range min=0 max=100 value=${vol.m*100} oninput="vol.m=this.value/100;saveSet()"> Sound <input type=range min=0 max=100 value=${vol.s*100} oninput="vol.s=this.value/100;saveSet()"></p>`}
function saveSet(){try{localStorage.setItem('mineempire_settings',JSON.stringify(vol))}catch(e){}}
function closeSub(){$('sub').hidden=true}
const bats=[];
function step3(dt){if(vol.p===false)parts.length=0;const d=depth();
if(d>12&&bats.length<3&&Math.random()<dt*.25){const a=Math.random()*6.28,tx=Math.floor(G.x/T+Math.cos(a)*9),ty=Math.floor(G.y/T+Math.sin(a)*7);if(get(tx,ty)===0&&ty>SURF+3&&vis.has(ty*W+tx))bats.push({x:tx*T,y:ty*T,hp:15+d/8,cd:0,ph:Math.random()*6,hit:0})}
const mx=mouse.x/S+cam.x,my=mouse.y/S+cam.y;
for(let i=bats.length;i--;){const b=bats[i];b.ph+=dt*14;b.cd-=dt;b.hit=Math.max(0,b.hit-dt);const dx=G.x+5-b.x-4,dy=G.y+7-b.y-3,l=Math.hypot(dx,dy)||1,nx=b.x+dx/l*38*dt+Math.sin(b.ph*.4)*12*dt,ny=b.y+dy/l*38*dt;
if(!sol(get(Math.floor((nx+4)/T),Math.floor((ny+3)/T)))){b.x=nx;b.y=ny}
if(l<9&&b.cd<=0){G.hp-=6+d/60;b.cd=1;vy=-110;snd(90,.15,'sawtooth',.06)}
if(mouse.down&&Math.hypot(b.x+4-mx,b.y+3-my)<12&&Math.hypot(b.x-G.x,b.y-G.y)<T*5){b.hp-=dmg()*dt*2;b.hit=.1}
if(b.hp<=0||l>260){if(b.hp<=0){const c=Math.round(4+d/8);G.coins+=c;G.earned+=c;G.kills++;gainXp(5);txt(b.x,b.y,'+'+c+' coins','#ffd23f');for(let k=0;k<8;k++)parts.push({x:b.x+4,y:b.y+3,vx:(Math.random()-.5)*100,vy:(Math.random()-.5)*100,l:.5,c:'#8a4cff'});snd(500,.1,'triangle')}bats.splice(i,1)}}}
function drawBat(b,cx,cy){const px=Math.floor(b.x-cx),py=Math.floor(b.y-cy),w=Math.sin(b.ph)>0?2:-1,c=b.hit>0?'#fff':'#4a2a6a';F(c,px+2,py+2,4,4);F(c,px-2,py+w+1,4,3);F(c,px+6,py+w+1,4,3);F('#f33',px+3,py+3,1,1);F('#f33',px+5,py+3,1,1);F(c,px+2,py+1,1,1);F(c,px+5,py+1,1,1)}
const PETS=[0,['Mining Mole','+25% mining damage',500],['Crystal Bat','+3 light radius',1200],['Golden Slime','+15% sell prices',2500]];
const petHTML=()=>PETS.slice(1).map((p,j)=>{const i=j+1,own=G.pets.includes(i);return`<div class=r><span>${p[0]} — ${p[1]}</span><button ${own?(G.pet===i?'disabled':''):(G.coins<p[2]?'disabled':'')} onclick="buyPet(${i})">${own?(G.pet===i?'Active':'Equip'):fmt(p[2])}</button></div>`}).join('')+(G.pet?`<div class=r><span>Dismiss pet</span><button onclick="G.pet=0;renderP()">Dismiss</button></div>`:'');
function buyPet(i){if(!G.pets.includes(i)){if(G.coins<PETS[i][2])return;G.coins-=PETS[i][2];G.pets.push(i)}G.pet=i;snd(800,.2,'triangle');renderP()}
function stepMets(dt){const k=Math.min(1,dt*4);if(!pet.x){pet.x=G.x;pet.y=G.y}pet.x+=(G.x+(face>0?-12:14)-pet.x)*k;pet.y+=(G.y-2+Math.sin(G.time*5)*2-pet.y)*k;
for(let i=mets.length;i--;){const m=mets[i];m.x+=m.vx*dt;m.y+=m.vy*dt;if(m.y>=(SURF-1)*T+4){const q=(SURF-1)*W+m.tx;if(get(m.tx,SURF-1)===0){G.mods[q]=92;tc.delete(q)}for(let j=0;j<14;j++)parts.push({x:m.tx*T+8,y:SURF*T-4,vx:(Math.random()-.5)*140,vy:-Math.random()*120,l:.7,c:Math.random()<.5?'#ff9a3a':'#ffd36a'});if(Math.abs(m.tx*T-G.x)<250){shake=4;snd(70,.35,'sawtooth',.08)}mets.splice(i,1)}}}
function rainStep(dt){if(rain>0){rain-=dt;if(rain<=0)toast('The rain stops')}else if(Math.random()<dt/200&&depth()<30){rain=50+Math.random()*40;toast('It starts to rain...')}}
function drawMets(cx,cy){for(const m of mets){for(let i=9;i>0;i--){ctx.globalAlpha=1-i*.1;F(i<4?'#ffd36a':'#ff6a2a',Math.floor(m.x-m.vx*i*.018-cx),Math.floor(m.y-m.vy*i*.018-cy),3,3)}ctx.globalAlpha=1;F('#fff',Math.floor(m.x-cx)-2,Math.floor(m.y-cy)-2,5,5)}}
function drawPet(cx,cy,t){if(!G.pet)return;const px=Math.floor(pet.x-cx),py=Math.floor(pet.y-cy),c=['','#8a6a4a','#8a4cff','#ffd23f'][G.pet],f=Math.sin(t*14)>0;F(c,px,py+3,8,5);F('rgba(0,0,0,.25)',px,py+7,8,1);F('#000',px+(face>0?5:2),py+4,1,1);
if(G.pet===1){F('#f0a0a0',px+(face>0?7:-1),py+5,2,2);F(c,px+1,py+2,2,1)}if(G.pet===2){F(c,px-3,py+(f?1:4),3,2);F(c,px+8,py+(f?1:4),3,2);F('#f33',px+(face>0?5:2),py+4,1,1)}if(G.pet===3){F(c,px+1,py+1,6,3);F('rgba(255,255,255,.55)',px+2,py+2,2,1)}}
function blob(c,x,y,gem,t,i){if(gem){ctx.globalAlpha=.25+.15*Math.sin(t*4+i+x);F(c,x-1,y-1,7,7);ctx.globalAlpha=1;F(c,x+2,y,1,5);F(c,x+1,y+1,3,3);F(c,x,y+2,5,1);F('rgba(255,255,255,.85)',x+1,y+1,1,1);F('rgba(0,0,0,.35)',x+3,y+3,1,1)}else{F('rgba(0,0,0,.4)',x+1,y+1,3,3);F(c,x,y,3,3);F('rgba(255,255,255,.55)',x,y,1,1)}}
function tile(id,x,y,px,py,t){const z=Z(y-SURF);if(id===92){const p=.6+.4*Math.sin(t*3+x);F('#2e2222',px,py,T,T);F('#473434',px+1,py+1,T-2,5);F('#1a1010',px+2,py+9,T-4,5);F(`rgba(255,${110+p*80|0},40,${.6+.4*p})`,px+3,py+4,2,7);F(`rgba(255,150,40,${p})`,px+9,py+2,2,9);F('#ffd36a',px+6,py+7,3,2);F('rgba(0,0,0,.3)',px,py+T-2,T,2);return}
if(id===99){F('#c2300a',px,py,T,T);for(let i=0;i<4;i++)F(`hsl(${25+Math.sin(t*3+i+x)*15},100%,${55+Math.sin(t*4+y+i*2)*10}%)`,px+((hash(x,y,i)*10)|0)+(i&1)*2,py+((hash(x,y,i+4)*10)|0),5,3);if(gid(x,y-1)!==99)F('#ffd36a',px,py,T,2);return}
F(id===16?'#8a5632':id===17?'#b98b4e':ZONES[z][2],px,py,T,T);if(id===17){F('rgba(0,0,0,.3)',px,py+5,T,1);F('rgba(0,0,0,.3)',px,py+10,T,1);F('rgba(255,255,255,.14)',px,py+6,T,1)}const h=hash(x,y,3);F('rgba(0,0,0,.14)',px,py+7+(h*3|0),T,1);F('rgba(0,0,0,.14)',px+(h*12|0)+2,py,1,7);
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
if(sky>0){const h=Math.min(VH,sky);F(mix('#0a1030','#5ab4ff',sun),0,0,VW,h);F(mix('#1a2a5a','#8fd0ff',sun),0,h*.55,VW,h*.45);
if(sun<.6)for(let i=0;i<50;i++)F(`rgba(255,255,255,${(.6-sun)*1.5})`,hash(i,1,1)*VW|0,hash(i,2,2)*h*.8|0,1,1);
{const e=(ph*2)%1,mx=VW*e-8,my=h-24-Math.sin(e*3.1416)*(h-48);if(ph<.5){F('#ffe27a',mx,my,16,16);F('#fff6c0',mx+2,my+2,12,12)}else{F('#e8ecff',mx,my,14,14);F('#b8c0e0',mx+3,my+4,3,3);F('#b8c0e0',mx+8,my+8,2,2)}}
ctx.globalAlpha=.25+.75*sun;for(let i=0;i<5;i++){const a=((i*150-cx*.15+t*4)%(VW+120)+VW+120)%(VW+120)-60,b=14+(i*9)%40;F('#fff',a,b,32,7);F('#fff',a+6,b-4,18,5);F('#dfeaf5',a,b+5,32,2)}ctx.globalAlpha=1;
for(let x=0;x<VW;x+=4){const hh=14+Math.sin((x+cx*.3)/22)*6+Math.sin((x+cx*.3)/9)*3;F(mix('#14262a','#5a9a62',sun),x,sky-hh,4,hh)}
if(rain>0)for(let i=0;i<80;i++){const rx=(hash(i,7,7)*VW-t*40)%VW,ry=(hash(i,8,8)*h+t*320+i*13)%h;F('rgba(170,200,255,.7)',(rx+VW)%VW,ry,1,4)}
}
const x0=Math.floor(cx/T),y0=Math.floor(cy/T);
for(let y=y0;y<=y0+Math.ceil(VH/T)+1;y++)for(let x=x0;x<=x0+Math.ceil(VW/T)+1;x++){if(x<0||x>=W||y<0||y>=H)continue;const v=vis.get(y*W+x);if(v===undefined&&y>SURF+2)continue;const id=gid(x,y);if(id===0&&y<SURF)continue;const px=Math.floor(x*T-cx),py=Math.floor(y*T-cy);
if(id===93||id===94)treeTile(id,px,py);else if(id===0||(id>=96&&id<99)||id===91||id===95){if(y>=SURF)wall(x,y,px,py);if(id===98)chest(px,py,t);if(id===91)waterTile(x,y,px,py,t);if(id===95)tableSprite(px,py);if(id===97)ladder(px,py);if(id===96)torchSprite(px,py,t,x)}else tile(id,x,y,px,py,t);
}
const hx=Math.floor((W/2+4)*T-cx),hy=Math.floor(SURF*T-cy);F('rgba(0,0,0,.25)',hx+40,hy,12,3);F('#b06a3a',hx,hy-32,40,32);for(let i=1;i<4;i++)F('rgba(0,0,0,.15)',hx,hy-i*8,40,1);F('#a02a2a',hx-4,hy-41,48,10);F('#d04a4a',hx-4,hy-41,48,2);F('#ffd23f',hx+8,hy-39,24,7);ctx.font='7px monospace';ctx.fillStyle='#000';ctx.fillText('SHOP',hx+10,hy-33);F('#4a2a10',hx+26,hy-20,9,20);F('#9fe0ff',hx+5,hy-24,12,10);F('#fff',hx+10,hy-24,1,10);F('#333',hx-14,hy-24,2,24);F('#ffe27a',hx-16,hy-28,6,5);
for(const b of bats)drawBat(b,cx,cy);
for(let i=0;i<Math.min(G.mach,8);i++){const dx=hx+60+i*12,wb=Math.floor(t*6+i)%2;F('#555',dx,hy-10,8,10);F('#999',dx+1,hy-9,2,8);F('#ffd23f',dx+3+wb,hy-4,3,3);F('#333',dx+3,hy,2,3)}
lightPass(x0,y0,cx,cy);drawMets(cx,cy);drawPet(cx,cy,t);
if(tgt){const b=get(tgt.x,tgt.y);if(b>0&&b!==99){const px=tgt.x*T-cx,py=tgt.y*T-cy,f=Math.min(1,tgt.p/(O[b][5]*10));ctx.strokeStyle='#fff';ctx.strokeRect(px+.5,py+.5,T-1,T-1);for(let i=0;i<Math.floor(f*9);i++)F('rgba(0,0,0,.65)',px+(hash(tgt.x,tgt.y,i+70)*13|0),py+(hash(tgt.x,tgt.y,i+80)*13|0),3,1);F('#000',px,py-5,T,4);F('#ffd23f',px+1,py-4,(T-2)*f,2)}}
const px=Math.floor(G.x-cx),py=Math.floor(G.y-cy),wk=Math.abs(vx)>1&&ground?Math.floor(t*10)%2:0,fr=face>0;
F('rgba(0,0,0,.4)',px-1,py+PH-1,PW+2,2);F('#2b3a8a',px+1+wk,py+11,3,3);F('#2b3a8a',px+6-wk,py+11,3,3);F('#6b4a2a',fr?px-2:px+8,py+5,3,6);F('#3a6bff',px+1,py+5,8,7);F('#6f93ff',px+1,py+5,8,1);F('#caa04a',px+1,py+9,8,1);F('#f1c27d',px+2,py+2,6,4);F('#000',fr?px+6:px+3,py+3,1,1);F('#ffd23f',px+1,py,8,3);F('#fff7b0',fr?px+8:px,py+1,2,2);
if(mouse.down){const a=Math.sin(t*16);F('#caa',px+(fr?PW:-6),py+6+a*3,6,2);F('#aaa',px+(fr?PW+4:-8),py+4+a*3,3,6)}else F('#caa',px+(fr?PW:-4),py+8,4,2);
for(const p of parts)F(p.c,Math.floor(p.x-cx),Math.floor(p.y-cy),2,2);
ctx.font='8px monospace';for(const q of texts){ctx.globalAlpha=Math.max(0,q.l);ctx.fillStyle='#000';ctx.fillText(q.s,q.x-cx+1,q.y-cy+1);ctx.fillStyle=q.c;ctx.fillText(q.s,q.x-cx,q.y-cy)}ctx.globalAlpha=1;const vg=ctx.createRadialGradient(VW/2,VH/2,VH*.35,VW/2,VH/2,VH*.95);vg.addColorStop(0,'rgba(0,0,0,0)');vg.addColorStop(1,'rgba(0,0,0,.45)');ctx.fillStyle=vg;ctx.fillRect(0,0,VW,VH)}
function hud(){const l=lvl(G.xp),b=25*(l-1)**2,n=25*l*l;$('hud').innerHTML=`<b>${fmt(G.coins)} coins</b> · Lv ${l}<div class=b><i style="width:${(G.xp-b)/(n-b)*100}%;background:#6af"></i></div>Depth <b>${depth()} m</b> · ${ZONES[Z(depth())][0]}<div class=b><i style="width:${G.hp}%;background:#e44"></i></div>${PN[G.pick]} Pickaxe · Bag ${total()}/${cap()}${atSurf()&&Math.abs(G.x-(W/2+5)*T)<48?'<br>[E] Shop':''}${nearTable()?'<br>[E] Craft':''}<br>${sun<.3?'Night':sun<.7?'Dusk/Dawn':'Day'}`}
// ---------- panels ----------
function openP(t){tab=t;$('panel').hidden=false;renderP();save(false)}
function closeP(){$('panel').hidden=true}
function renderP(){const tabs=[['shop','Shop'],['bag','Bag'],['craft','Craft'],['codex','Codex'],['menu','Menu']].map(t=>`<button ${t[0]===tab?'disabled':''} onclick="openP('${t[0]}')">${t[1]}</button>`).join(' ');
let h=`<div class=r><div>${tabs}</div><div><b>${fmt(G.coins)} coins</b> <button onclick="closeP()">X</button></div></div>`;
if(tab==='shop'){h+=`<p>Market today: x${mkt().toFixed(2)}</p>`;if(!atSurf())h+='<p>The shop only trades at the surface. Press R to recall.</p>';else{
h+=`<div class=r><span>Sell everything (${total()} items)</span><button onclick="sellAll()">+${fmt(worth())}</button></div>`;
if(G.pick<19){const n=G.pick+1;h+=`<div class=r><span>${PN[n]} Pickaxe — dmg ${pDmg(n).toFixed(0)}/s</span><button ${G.coins<pPrice(n)?'disabled':''} onclick="buyPick()">${fmt(pPrice(n))}</button></div>`}else h+='<p>All pickaxes owned!</p>';
const ks=['p','b','l'];UPS.forEach((u,i)=>{const n=G.up[ks[i]],c=Math.round(u[1]*1.6**n);h+=`<div class=r><span>${u[0]} — level ${n}</span><button ${G.coins<c?'disabled':''} onclick="buyUp(${i})">${fmt(c)}</button></div>`})}}
if(tab==='craft')h+=craftHTML();
if(tab==='shop'&&atSurf()){h+=`<div class=r><span>Ladders x10 (have ${G.items.ladder})</span><button ${G.coins<15?'disabled':''} onclick="buyItem('ladder',10,15)">15</button></div><div class=r><span>Torches x10 (have ${G.items.torch})</span><button ${G.coins<25?'disabled':''} onclick="buyItem('torch',10,25)">25</button></div>`+drillHTML()+petHTML()}
if(tab==='bag'){h+=`<div class=r><span>Wood ${G.inv[94]||0} → Planks (x2)</span><button ${G.inv[94]?'':'disabled'} onclick="craft()">Craft</button></div>`;h+=`<div class=r><span>${total()}/${cap()} items</span><span><button onclick="sortBy='r';renderP()">Sort rarity</button> <button onclick="sortBy='q';renderP()">Sort qty</button></span></div>`;
const e=Object.entries(G.inv).filter(a=>a[1]>0).sort((a,b)=>sortBy==='q'?b[1]-a[1]:O[b[0]][2]-O[a[0]][2]);if(!e.length)h+='<p>Empty. Go mine something!</p>';
for(const [i,q] of e){const o=O[i],r=RC(o[2]);h+=`<div class=r><span><i class=sw style="background:${o[1]}"></i>${o[0]} x${q} <small style="color:${r[1]}">${r[0]}</small></span><button ${atSurf()?'':'disabled'} onclick="sell(${i})">Sell ${fmt(Math.floor(o[2]*q*mkt()))}</button></div>`}}
if(tab==='codex'){h+=`<p>Discovered ${Object.keys(G.disc).filter(k=>k<=15).length}/15 minerals</p>`;for(let i=1;i<16;i++){const o=O[i],f=G.disc[i],r=RC(o[2]);h+=`<div class=r><span><i class=sw style="background:${f?o[1]:'#000'}"></i>${f?o[0]:'???'} ${f?`<small style="color:${r[1]}">${r[0]}</small>`:''}</span><small>${f?`${o[2]} coins · from ${o[3]} m`:'undiscovered'}</small></div>`}}
if(tab==='menu'){h+=`<p>Blocks mined ${fmt(G.blocks)} · Max depth ${G.maxD} m · Level ${lvl(G.xp)} · Playtime ${Math.floor(G.time/60)} min</p><p>Achievements ${G.ach.length}/${ACH.length}: ${ACH.map((a,i)=>G.ach.includes(i)?'✔ '+a[0]:'· '+a[0]).join(' | ')}</p>
${setHTML()}<button onclick="save(true)">Save</button> <button onclick="G.mute=!G.mute;renderP()">Sound: ${G.mute?'OFF':'ON'}</button> <button onclick="exp()">Export</button> <button onclick="imp()">Import</button> <button onclick="reset()">Reset</button><textarea id=ex placeholder="Export / import save code here"></textarea>`}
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
if(e.code==='KeyE'){if(nearTable())openP('craft');else if(atSurf()&&Math.abs(G.x-(W/2+5)*T)<48)openP('shop')}if(e.code==='KeyR'&&$('panel').hidden)recall();if(/^Digit[1-4]$/.test(e.code))sel=+e.code[5]-1;if(e.code==='KeyQ'){nextBlk();sel=3}});
addEventListener('keyup',e=>keys[e.code]=false);
cv.addEventListener('mousemove',e=>{mouse.x=e.offsetX;mouse.y=e.offsetY});
cv.addEventListener('mousedown',e=>{mouse.x=e.offsetX;mouse.y=e.offsetY;if(e.button===2){if(running&&$('panel').hidden)place()}else mouse.down=true});addEventListener('wheel',e=>{sel=(sel+(e.deltaY>0?1:3))%4});
addEventListener('mouseup',()=>mouse.down=false);cv.addEventListener('contextmenu',e=>e.preventDefault());
function start(){$('start').hidden=true;running=true;seen.clear();tc.clear();tlm=null;const off=Math.min(3600,(Date.now()-(G.ts||Date.now()))/1000);if(G.mach&&off>30){const b=G.prod;produce(Math.min(500,Math.floor(off/8*G.mach)));toast('Drills produced '+(G.prod-b)+' items while you were away')}if(!G.blocks)toast('Hold left-click to mine. Walk right to the shop (E) to sell. Dig down!');snd(440,.2)}
$('play').onclick=()=>{if(localStorage.getItem(K)&&!confirm('This replaces your current save. Continue?'))return;G=def();save(false);start()};
$('cont').onclick=()=>{const g=load(localStorage.getItem(K)||'');if(g){G=g;start()}else toast('No valid save found')};
setInterval(()=>running&&save(true),30000);setInterval(()=>{hud();hotbar();minimap()},150);setInterval(music,450);
addEventListener('beforeunload',()=>running&&save(false));
let last=0;function frame(t){const dt=Math.min(.05,(t-last)/1000||0);last=t;try{const ctx_=Math.max(0,Math.min(W*T-VW,G.x-VW/2)),cty=Math.max(-80,Math.min(H*T-VH,G.y-VH/2)),ck=Math.min(1,dt*9);cam.x=Math.abs(ctx_-cam.x)>150?ctx_:cam.x+(ctx_-cam.x)*ck;cam.y=Math.abs(cty-cam.y)>150?cty:cam.y+(cty-cam.y)*ck;if(!running)G.time+=dt*4;calcVis();if(running&&$('panel').hidden)update(dt);draw()}catch(e){console.error(e)}requestAnimationFrame(frame)}
requestAnimationFrame(frame);

$('setb').onclick=()=>{$('sub').innerHTML='<h2>Settings</h2>'+setHTML()+'<button onclick="closeSub()">Back</button>';$('sub').hidden=false};
$('credb').onclick=()=>{$('sub').innerHTML='<h2>Credits</h2><p>MINE EMPIRE — made with Claude.<br>All art and sound generated in code.</p><button onclick="closeSub()">Back</button>';$('sub').hidden=false};
