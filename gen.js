// Générateurs de questions de calcul (réponses calculées par le code).
// Chaque simulation utilise une graine fixe : même simulation = mêmes questions.
let R=Math.random;
function RNG(seed){let a=seed>>>0;return function(){a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
function hashStr(s){let h=2166136261;for(const c of s){h^=c.charCodeAt(0);h=Math.imul(h,16777619)}return h>>>0}
const ri=(a,b)=>a+Math.floor(R()*(b-a+1));
const pk=arr=>arr[Math.floor(R()*arr.length)];
function shufR(a){a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(R()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a||1}
function num(x){if(!Number.isInteger(x))x=Math.round(x*1000)/1000;return String(x).replace("-","−")}
const pn=x=>x<0?"("+num(x)+")":num(x);
function fr(n,d){if(d<0){n=-n;d=-d}const g=gcd(n,d);n/=g;d/=g;return d===1?num(n):num(n)+"/"+d}
const mx=M=>"{{M:"+M.map(r=>r.map(num).join(",")).join(";")+"}}";
const C=(n,k)=>{let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return Math.round(r)};
const fact=n=>n<=1?1:n*fact(n-1);
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
const tp=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const det3=m=>m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
function rank3(m){if(det3(m)!==0)return 3;for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)for(let c=0;c<3;c++)for(let d=c+1;d<3;d++)if(m[a][c]*m[b][d]-m[a][d]*m[b][c]!==0)return 2;return m.some(r=>r.some(x=>x!==0))?1:0}
function lin(cs,vs){let s="";cs.forEach((c,i)=>{if(c===0)return;const ab=Math.abs(c),t=(ab===1&&vs[i]?"":ab)+vs[i];if(!s)s=(c<0?"−":"")+t;else s+=(c<0?" − ":" + ")+t});return s||"0"}
function pct(x){return num(Math.round(x*10)/10)+" %"}

function mk(t,q,correct,distr,e,c){
  const o=[String(correct)];
  for(const d of distr){const s=String(d);if(s&&!o.includes(s)&&!/NaN|undefined|Infinity/.test(s))o.push(s);if(o.length===4)break}
  const m=String(correct).replace(/−/g,"-").match(/^(-?\d+(?:\.\d+)?)(.*)$/);
  if(m){const v=parseFloat(m[1]);for(const dv of [1,-1,2,-2,3,5,10]){if(o.length>=4)break;const s=num(v+dv)+m[2];if(!o.includes(s))o.push(s)}}
  // Repli général : modifier un des nombres de la bonne réponse (matrices, vecteurs, listes…)
  const cs=String(correct),toks=[...cs.matchAll(/−?\d+(?:\.\d+)?/g)];
  for(let ti=toks.length-1;ti>=0&&o.length<4;ti--)for(const dv of [1,-1,2]){if(o.length>=4)break;const tk=toks[ti],v=parseFloat(tk[0].replace("−","-")),s=cs.slice(0,tk.index)+num(v+dv)+cs.slice(tk.index+tk[0].length);if(!o.includes(s))o.push(s)}
  return {t,q,c,o:o.slice(0,4),a:0,e,gen:true};
}

const G={LA:[],PS:[],AN:[],ML:[],PR:[]};

/* ======================= ALGÈBRE LINÉAIRE ======================= */
G.LA.push(function(){ // det 2x2
  let a,b,c,d,D;do{a=ri(-4,7);b=ri(-4,7);c=ri(-4,7);d=ri(-4,7);D=a*d-b*c}while(D===0||!a||!b||!c||!d);
  return mk("LA",`What is the determinant of ${mx([[a,b],[c,d]])} ?`,num(D),[num(a*d+b*c),num(-D),num(a+d),num(a*d)],
  `det = ad − bc = ${pn(a)}×${pn(d)} − ${pn(b)}×${pn(c)} = ${num(a*d)} − ${pn(b*c)} = ${num(D)}.`)});
G.LA.push(function(){ // det 3x3
  let m,D;do{m=[0,1,2].map(()=>[ri(-2,3),ri(-2,3),ri(-2,3)]);D=det3(m)}while(D===0);
  const[[a,b,c],[d,e,f],[g,h,i]]=m,t1=e*i-f*h,t2=d*i-f*g,t3=d*h-e*g,w=a*t1+b*t2+c*t3;
  return mk("LA",`Compute det(A) for A = ${mx(m)}.`,num(D),[num(w),num(-D),num(a*e*i),num(D+2)],
  `Développement selon la 1re ligne (signes + − +) : det = a(ei − fh) − b(di − fg) + c(dh − eg) = ${pn(a)}×${pn(t1)} − ${pn(b)}×${pn(t2)} + ${pn(c)}×${pn(t3)} = ${num(D)}. Piège : oublier le signe « − » du 2e terme.`)});
G.LA.push(function(){ // valeurs propres 2x2
  let l1,l2,a,b,c,d;for(;;){l1=ri(-3,6);l2=ri(-3,6);if(l1===l2)continue;const tr=l1+l2,de=l1*l2;a=ri(-2,6);d=tr-a;const bc=a*d-de;if(bc===0)continue;const dv=[1,2,3,-1,-2,-3].filter(x=>bc%x===0&&Math.abs(bc/x)<=9);if(!dv.length)continue;b=pk(dv);c=bc/b;break}
  const S=(x,y)=>`${num(Math.min(x,y))} and ${num(Math.max(x,y))}`,lo=Math.min(l1,l2),hi=Math.max(l1,l2);
  return mk("LA",`What are the eigenvalues of ${mx([[a,b],[c,d]])} ?`,S(lo,hi),[S(-lo,-hi),S(a,d),S(lo-1,hi+1),S(lo+1,hi+1),S(lo,hi+2)],
  `λ² − (trace)λ + det = 0, avec trace = ${num(a+d)} et det = ${num(a*d-b*c)}. Il faut deux nombres de somme ${num(a+d)} et de produit ${num(a*d-b*c)} : ${S(lo,hi)}. Astuce QCM : vérifie somme = trace et produit = det.`)});
G.LA.push(function(){ // produit matriciel
  let A,B;const r=()=>[[ri(-2,4),ri(-2,4)],[ri(-2,4),ri(-2,4)]];do{A=r();B=r()}while(JSON.stringify(mm(A,B))===JSON.stringify(mm(B,A)));
  const AB=mm(A,B),BA=mm(B,A),H=A.map((row,i)=>row.map((x,j)=>x*B[i][j])),T=mm(A,tp(B)),T2=mm(tp(A),B);
  return mk("LA",`Let A = ${mx(A)} and B = ${mx(B)}. Compute AB.`,mx(AB),[mx(BA),mx(H),mx(T),mx(T2)],
  `Case (i, j) de AB = ligne i de A · colonne j de B. Ex. case (1,1) : ${pn(A[0][0])}×${pn(B[0][0])} + ${pn(A[0][1])}×${pn(B[1][0])} = ${num(AB[0][0])}. BA = ${mx(BA)} est différent : le produit matriciel n'est pas commutatif.`)});
G.LA.push(function(){ // inverse 2x2 (det = 1)
  const k=pk([1,2,3,-1,-2]),m=pk([1,2,-1,-2,3]),A=[[1+k*m,k],[m,1]],I=[[1,-k],[-m,1+k*m]];
  return mk("LA",`What is the inverse of ${mx(A)} ?`,mx(I),[mx([[1,k],[m,1+k*m]]),mx([[1+k*m,-k],[-m,1]]),mx([[1,-m],[-k,1+k*m]]),mx([[-1,k],[m,-1-k*m]])],
  `det = ${pn(1+k*m)}×1 − ${pn(k)}×${pn(m)} = 1. Inverse d'une 2×2 : échanger a et d, changer le signe de b et c, diviser par det (= 1). Vérification : A × A⁻¹ = I.`)});
G.LA.push(function(){ // orthogonalité
  let a,b,c,d,e,s,k;do{a=ri(-3,4);b=ri(-3,4);c=ri(-3,4);d=ri(-3,4);e=pk([1,2,-1,-2]);s=a*c+b*d;k=-s/e}while(s===0||!Number.isInteger(k));
  return mk("LA",`For which value of k are u = (${num(a)}, ${num(b)}, k) and v = (${num(c)}, ${num(d)}, ${num(e)}) orthogonal?`,num(k),[num(-k),num(s),num(k+1),num(-s)],
  `Orthogonaux ⇔ u · v = 0 : ${pn(a)}×${pn(c)} + ${pn(b)}×${pn(d)} + ${pn(e)}k = ${num(s)} + ${pn(e)}k = 0, donc k = ${num(k)}.`)});
G.LA.push(function(){ // rang
  const r=pk([1,2,2,3]);let M,al,be;
  for(;;){const r1=[ri(-2,3),ri(-2,3),ri(-2,3)],r2=[ri(-2,3),ri(-2,3),ri(-2,3)];al=pk([1,2,-1,3]);be=pk([1,-1,2]);
    if(r===1)M=[r1,r1.map(x=>al*x),r1.map(x=>be*x)];else if(r===2)M=[r1,r2,r1.map((x,i)=>al*x+be*r2[i])];else M=[r1,r2,[ri(-2,3),ri(-2,3),ri(-2,3)]];
    if(rank3(M)===r)break}
  const ex=r===1?`Les lignes 2 et 3 sont proportionnelles à la ligne 1 (×${num(al)} et ×${num(be)}) : une seule ligne indépendante, rang 1.`:r===2?`Ligne 3 = ${num(al)}×ligne 1 + ${num(be)}×ligne 2 (dépendante), et les lignes 1 et 2 ne sont pas proportionnelles : rang 2. (On peut aussi vérifier que det = 0.)`:`det = ${num(det3(M))} ≠ 0, donc les 3 lignes sont indépendantes : rang 3.`;
  return mk("LA",`What is the rank of ${mx(M)} ?`,String(r),["1","2","3","0"],ex)});
G.LA.push(function(){ // propriétés du déterminant
  const v=ri(0,2);
  if(v===0){const n=pk([2,3,4]),d=pk([2,3,-2,5]),k=pk([2,3,-1,-2]),ans=Math.pow(k,n)*d;
    return mk("LA",`A is a ${n}×${n} matrix with det(A) = ${num(d)}. What is det(${num(k)}A)?`,num(ans),[num(k*d),num(Math.pow(k,n+1)*d),num(k*k*d),num(-ans),num(Math.pow(k,n-1)*d)],
    `det(kA) = kⁿ det(A) pour une matrice n×n (chaque ligne est multipliée par k). Ici ${pn(k)}^${n} × ${pn(d)} = ${num(ans)}.`)}
  if(v===1){const a=pk([2,3,4,6]),b=pk([2,3,-1,5]);
    return mk("LA",`A and B are 3×3 matrices with det(A) = ${a} and det(B) = ${num(b)}. What is det(A Bᵀ A⁻¹)?`,num(b),[num(a*b),num(a*a*b),fr(b,a),num(-b)],
    `det(A Bᵀ A⁻¹) = det(A) × det(Bᵀ) × 1/det(A) = det(B) = ${num(b)} (det(Bᵀ) = det(B) et det(A⁻¹) = 1/det(A)).`)}
  const d=pk([2,-2,3,-1,-3]);
  return mk("LA",`det(A) = ${num(d)}. What is det(A³)?`,num(d*d*d),[num(3*d),num(d*d),num(-d*d*d),num(d)],`det(AB) = det(A)det(B), donc det(A³) = det(A)³ = ${pn(d)}³ = ${num(d*d*d)}.`)});
G.LA.push(function(){ // normes
  const T=pk([[3,4,0],[1,2,2],[2,3,6],[1,4,8],[2,6,9],[4,4,7]]),v=shufR(T).map(x=>R()<.5?-x:x);
  const L1=T.reduce((s,x)=>s+x,0),sq=T.reduce((s,x)=>s+x*x,0),L2=Math.round(Math.sqrt(sq)),Li=Math.max(...T),w=pk(["L2","L1","L∞"]);
  const ans=w==="L2"?L2:w==="L1"?L1:Li,name=w==="L2"?"Euclidean (L2)":w==="L1"?"L1 (Manhattan)":"L∞ (maximum)";
  return mk("LA",`What is the ${name} norm of v = (${v.map(num).join(", ")})?`,num(ans),[L1,L2,Li,sq].filter(x=>x!==ans).map(num),
  `L1 = somme des valeurs absolues = ${L1} ; L2 = √(somme des carrés) = √${sq} = ${L2} ; L∞ = plus grande valeur absolue = ${Li}.`)});
G.LA.push(function(){ // système 2x2
  let a,b,c,d,x,y;do{a=ri(-3,4);b=ri(-3,4);c=ri(-3,4);d=ri(-3,4);x=ri(-4,5);y=ri(-4,5)}while(a*d-b*c===0||x===y||!a||!d||!b);
  const e=a*x+b*y,f=c*x+d*y,S=(p,q)=>`x = ${num(p)}, y = ${num(q)}`;
  return mk("LA",`Solve the system: ${lin([a,b],["x","y"])} = ${num(e)} and ${lin([c,d],["x","y"])} = ${num(f)}.`,S(x,y),[S(y,x),S(-x,-y),S(x,-y),S(x+1,y-1)],
  `det = ${num(a*d-b*c)} ≠ 0 : solution unique. Par élimination on trouve x = ${num(x)}, y = ${num(y)}. Vérification : ${pn(a)}×${pn(x)} + ${pn(b)}×${pn(y)} = ${num(e)} ✓ et ${pn(c)}×${pn(x)} + ${pn(d)}×${pn(y)} = ${num(f)} ✓. Astuce QCM : tester chaque option dans les deux équations.`)});
G.LA.push(function(){ // matrice × vecteur
  const A=[[ri(-2,3),ri(-2,3),ri(-2,3)],[ri(-2,3),ri(-2,3),ri(-2,3)]],x=[ri(-2,3),ri(-2,3),ri(1,3)],y=A.map(r=>r.reduce((s,v,i)=>s+v*x[i],0)),xr=x.slice().reverse(),yr=A.map(r=>r.reduce((s,v,i)=>s+v*xr[i],0));
  const P=v=>`(${v.map(num).join(", ")})`;
  return mk("LA",`Compute Ax for A = ${mx(A)} and x = (${x.map(num).join(", ")})ᵀ.`,P(y),[P(yr),P(y.map(v=>-v)),P([y[0]+1,y[1]]),P([y[1],y[0]]),P(A.map(r=>r.reduce((s,v)=>s+v,0)))],
  `Chaque composante = ligne de A · x. Ligne 1 : ${A[0].map((v,i)=>pn(v)+"×"+pn(x[i])).join(" + ")} = ${num(y[0])}. Ligne 2 : ${A[1].map((v,i)=>pn(v)+"×"+pn(x[i])).join(" + ")} = ${num(y[1])}. Une matrice 2×3 fois un vecteur de taille 3 donne un vecteur de taille 2.`)});
G.LA.push(function(){ // fonctions des valeurs propres
  let p,q;do{p=ri(-3,5);q=ri(-3,5)}while(p===q||!p||!q);const v=ri(0,2);
  if(v===0)return mk("LA",`A 2×2 matrix A has eigenvalues ${num(p)} and ${num(q)}. What is trace(A²)?`,num(p*p+q*q),[num((p+q)*(p+q)),num(p+q),num(2*(p+q)),num(p*q)],`Les valeurs propres de A² sont ${num(p)}² et ${num(q)}². trace = somme des valeurs propres = ${num(p*p)} + ${num(q*q)} = ${num(p*p+q*q)}.`);
  if(v===1){const c=pk([1,2,3,-1]);const S=(x,y)=>`${num(Math.min(x,y))} and ${num(Math.max(x,y))}`;
    return mk("LA",`A has eigenvalues ${num(p)} and ${num(q)}. What are the eigenvalues of A ${c<0?"−":"+"} ${Math.abs(c)}I?`,S(p+c,q+c),[S(p*c,q*c),S(p,q),S(p-c,q-c),S(p+c,q)],`Si Av = λv alors (A + cI)v = (λ + c)v : on ajoute c à chaque valeur propre → ${S(p+c,q+c)}.`)}
  return mk("LA",`A has eigenvalues ${num(p)} and ${num(q)}. What is det(A⁻¹)?`,fr(1,p*q),[num(p*q),fr(1,p+q),fr(-1,p*q),fr(2,p*q)],`det(A) = produit des valeurs propres = ${num(p*q)}, et det(A⁻¹) = 1/det(A) = ${fr(1,p*q)}.`)});

/* ======================= PROBABILITÉS & STATS ======================= */
G.PS.push(function(){ // somme de 2 dés
  const s=pk([3,4,5,6,8,9,10,11]),n=6-Math.abs(s-7),pairs=[];for(let i=1;i<=6;i++){const j=s-i;if(j>=1&&j<=6)pairs.push(`(${i},${j})`)}
  return mk("PS",`Two fair dice are rolled. What is the probability that the sum equals ${s}?`,fr(n,36),[fr(n+1,36),fr(1,11),fr(s,36),fr(n,12),fr(1,6)],`36 résultats équiprobables. Cas favorables : ${pairs.join(", ")} = ${n}. P = ${n}/36 = ${fr(n,36)}.`)});
G.PS.push(function(){ // binomiale
  if(R()<.5){const n=ri(3,6),k=ri(1,n-1),c=C(n,k),d=Math.pow(2,n);
    return mk("PS",`A fair coin is tossed ${n} times. What is the probability of getting exactly ${k} heads?`,fr(c,d),[fr(1,d),fr(k,n),fr(c,2*d),fr(c+1,d)],`Loi binomiale : C(${n},${k}) × (1/2)^${n} = ${c}/${d} = ${fr(c,d)}.`)}
  const n=ri(3,4),k=ri(1,n-1),c=C(n,k),d=Math.pow(3,n);
  return mk("PS",`A fair die is rolled ${n} times. A “success” is rolling a 1 or a 2. What is the probability of exactly ${k} successes?`,fr(c*Math.pow(2,n-k),d),[fr(Math.pow(2,n-k),d),fr(c*Math.pow(2,k),d),fr(k,n),fr(c,d)],`p = 2/6 = 1/3. Binomiale : C(${n},${k}) (1/3)^${k} (2/3)^${n-k} = ${c} × ${Math.pow(2,n-k)} / ${d} = ${fr(c*Math.pow(2,n-k),d)}.`)});
G.PS.push(function(){ // Bayes test
  let p,s,f,TP,FP,post;do{p=pk([1,2,5,10,20]);s=pk([80,90,95,99]);f=pk([2,5,10,20]);TP=p*s;FP=(100-p)*f;post=TP/(TP+FP)}while(Math.abs(post*100-s)<3);
  return mk("PS",`A disease affects ${p}% of a population. A test detects it in ${s}% of sick people (sensitivity) and gives a positive result for ${f}% of healthy people. A random person tests positive. What is (approximately) the probability that they are sick?`,pct(post*100),[pct(s),pct(100-f),pct(p),pct(Math.min(99,post*200))],
  `Imagine 10 000 personnes : ${p*100} malades → ${num(TP)} positifs ; ${10000-p*100} sains → ${num(FP)} faux positifs. P(malade | +) = ${num(TP)} / (${num(TP)} + ${num(FP)}) ≈ ${pct(post*100)}. Piège : ne pas confondre avec la sensibilité (${s} %).`)});
G.PS.push(function(){ // E / Var discrète
  const P=pk([[20,50,30],[10,60,30],[25,25,50],[40,40,20],[30,30,40]]);let xs;do{xs=[ri(0,5),ri(0,5),ri(0,5)].sort((a,b)=>a-b)}while(new Set(xs).size<3);
  const E=xs.reduce((s,x,i)=>s+x*P[i],0)/100,E2=xs.reduce((s,x,i)=>s+x*x*P[i],0)/100,V=E2-E*E,tab=xs.map((x,i)=>`P(X = ${x}) = ${P[i]/100}`).join(", ");
  if(R()<.5)return mk("PS",`A random variable X has ${tab}. What is E[X]?`,num(E),[num((xs[0]+xs[1]+xs[2])/3),num(E2),num(E+0.5),num(V)],`E[X] = Σ x·P(x) = ${xs.map((x,i)=>x+"×"+P[i]/100).join(" + ")} = ${num(E)}.`);
  return mk("PS",`A random variable X has ${tab}. What is Var(X)?`,num(V),[num(E2),num(E2+E*E),num(E),num(V+1)],`E[X] = ${num(E)}, E[X²] = ${xs.map((x,i)=>x*x+"×"+P[i]/100).join(" + ")} = ${num(E2)}. Var(X) = E[X²] − E[X]² = ${num(E2)} − ${num(E*E)} = ${num(V)}.`)});
G.PS.push(function(){ // transformation linéaire
  const m=ri(-2,5),v=ri(1,6),a=pk([2,3,-2,-3,4]),b=ri(-5,6),w=ri(0,2);
  if(w===0)return mk("PS",`E[X] = ${num(m)} and Var(X) = ${v}. What is Var(${num(a)}X ${b<0?"−":"+"} ${Math.abs(b)})?`,num(a*a*v),[num(a*v),num(a*a*v+b),num(a*v+b),num(Math.abs(a)*v)],`Var(aX + b) = a² Var(X) : la constante ne disperse pas. ${pn(a)}² × ${v} = ${num(a*a*v)}.`);
  if(w===1)return mk("PS",`E[X] = ${num(m)} and Var(X) = ${v}. What is E[${num(a)}X ${b<0?"−":"+"} ${Math.abs(b)}]?`,num(a*m+b),[num(a*m),num(a*a*m+b),num(m+b),num(a*(m+b))],`E[aX + b] = a E[X] + b = ${pn(a)}×${pn(m)} + ${pn(b)} = ${num(a*m+b)}.`);
  const T=pk([[3,4,5],[6,8,10],[5,12,13],[9,12,15]]);
  return mk("PS",`X and Y are independent with standard deviations ${T[0]} and ${T[1]}. What is the standard deviation of X − Y?`,num(T[2]),[num(T[0]+T[1]),num(T[1]-T[0]),num(T[2]*T[2]),num(T[0]*T[1])],`Var(X − Y) = Var(X) + Var(Y) (indépendantes, même avec un « − ») = ${T[0]*T[0]} + ${T[1]*T[1]} = ${T[2]*T[2]}. Écart-type = √${T[2]*T[2]} = ${T[2]}.`)});
G.PS.push(function(){ // lois usuelles
  const v=ri(0,4);
  if(v===0){let a,b;do{a=ri(-3,4);b=ri(a+2,a+9)}while((b-a)%2);return mk("PS",`X is uniform on [${num(a)}, ${num(b)}]. What is Var(X)?`,fr((b-a)*(b-a),12),[fr(b-a,12),fr((b-a)*(b-a),4),num((a+b)/2),fr((b-a)*(b-a),6)],`Uniforme [a, b] : Var = (b − a)²/12 = ${(b-a)*(b-a)}/12 = ${fr((b-a)*(b-a),12)}. (E = (a + b)/2 = ${num((a+b)/2)}.)`)}
  if(v===1){const n=pk([8,10,12,16,20]),p=pk([[1,2],[1,4],[3,4]]);return mk("PS",`X ~ Binomial(n = ${n}, p = ${p[0]}/${p[1]}). What is Var(X)?`,fr(n*p[0]*(p[1]-p[0]),p[1]*p[1]),[fr(n*p[0],p[1]),fr(n*p[0]*p[0],p[1]*p[1]),fr(p[0]*(p[1]-p[0]),p[1]*p[1]),num(n)],`Binomiale : Var = np(1 − p) = ${n} × ${p[0]}/${p[1]} × ${p[1]-p[0]}/${p[1]} = ${fr(n*p[0]*(p[1]-p[0]),p[1]*p[1])}. (E = np = ${fr(n*p[0],p[1])}.)`)}
  if(v===2){const l=ri(2,9);return mk("PS",`X ~ Poisson(λ = ${l}). What is Var(X)?`,num(l),[num(l*l),"√"+l,fr(1,l),num(2*l)],`Pour une loi de Poisson, E[X] = Var(X) = λ = ${l}.`)}
  if(v===3){const k=pk([4,5,6,8,10]);return mk("PS",`Each trial succeeds independently with probability 1/${k}. What is the expected number of trials needed to get the first success?`,num(k),[num(k-1),fr(1,k),num(k/2),num(k+1)],`Loi géométrique (nombre d'essais jusqu'au 1er succès) : E = 1/p = ${k}.`)}
  const l=pk([2,4,5,10]);return mk("PS",`The waiting time T (in minutes) follows an exponential distribution with rate λ = ${l} per minute. What is E[T]?`,fr(1,l),[num(l),fr(1,l*l),num(l*l),fr(2,l)],`Exponentielle : E[T] = 1/λ = ${fr(1,l)} minute (et Var = 1/λ² = ${fr(1,l*l)}).`)});
G.PS.push(function(){ // urne sans remise
  const r=ri(2,6),b=ri(2,6),n=r+b;
  return mk("PS",`An urn contains ${r} red and ${b} blue balls. Two balls are drawn without replacement. What is the probability that both are red?`,fr(r*(r-1),n*(n-1)),[fr(r*r,n*n),fr(r,n),fr(r*(r-1),n*n),fr(r-1,n-1)],`Sans remise : ${r}/${n} × ${r-1}/${n-1} = ${fr(r*(r-1),n*(n-1))}. Avec remise ce serait (${r}/${n})² — piège classique.`)});
G.PS.push(function(){ // au moins un
  const k=pk([2,3,4,6]),n=ri(2,4),T=Math.pow(k,n),F=Math.pow(k-1,n),obj=k===2?"head with a fair coin":k===6?"six with a fair die":`success (probability 1/${k} per trial)`;
  return mk("PS",`What is the probability of getting at least one ${obj} in ${n} independent trials?`,fr(T-F,T),[fr(n,k),fr(1,T),fr(F,T),fr(T-1,T)],`Passer par le contraire : P(au moins un) = 1 − P(aucun) = 1 − (${k-1}/${k})^${n} = 1 − ${F}/${T} = ${fr(T-F,T)}.`)});
G.PS.push(function(){ // loi normale
  const mu=pk([50,60,100,170,500]),sg=pk([5,10,15,20]),c=pk([["between",1,"68 %"],["between",2,"95 %"],["above",1,"16 %"],["above",2,"2.5 %"],["below",-1,"16 %"],["below",-2,"2.5 %"],["above",0,"50 %"]]);
  let q,ex;if(c[0]==="between"){q=`between ${mu-c[1]*sg} and ${mu+c[1]*sg}`;ex=`L'intervalle μ ± ${c[1]}σ contient environ ${c[2]} des valeurs (règle 68-95-99,7).`}
  else if(c[1]===0){q=`above ${mu}`;ex="La loi normale est symétrique : la moitié des valeurs est au-dessus de la moyenne."}
  else{const x=mu+c[1]*sg;q=`${c[0]} ${x}`;ex=`${x} est à ${Math.abs(c[1])}σ de la moyenne. Entre μ ± ${Math.abs(c[1])}σ il y a ${Math.abs(c[1])===1?"68":"95"} %, donc ${Math.abs(c[1])===1?"32":"5"} % à l'extérieur, la moitié de chaque côté : ${c[2]}.`}
  return mk("PS",`Scores follow a normal distribution with mean ${mu} and standard deviation ${sg}. Approximately what fraction of scores is ${q}?`,c[2],shufR(["68 %","95 %","2.5 %","16 %","50 %","34 %","5 %","99.7 %"].filter(x=>x!==c[2])),ex)});
G.PS.push(function(){ // TCL
  const s=pk([10,12,15,20,30,40]),n=pk([4,9,16,25,100]),r=Math.sqrt(n);
  return mk("PS",`A population has standard deviation σ = ${s}. What is the standard deviation of the mean of a random sample of size n = ${n}?`,num(s/r),[num(s/n),num(s),num(s*r),num(s*s/n)],`Erreur standard = σ/√n = ${s}/√${n} = ${s}/${r} = ${num(s/r)} (théorème central limite).`)});
G.PS.push(function(){ // médiane / moyenne
  const n=pk([6,7]);let d;do{d=Array.from({length:n},()=>ri(1,15))}while(new Set(d).size<n-1);
  const s=d.slice().sort((a,b)=>a-b),med=n%2?s[(n-1)/2]:(s[n/2-1]+s[n/2])/2,mean=d.reduce((a,b)=>a+b,0)/n;
  if(R()<.6)return mk("PS",`What is the median of the data: ${d.join(", ")}?`,num(med),[num(Math.round(mean*100)/100),num(n%2?d[(n-1)/2]:(d[n/2-1]+d[n/2])/2),num(s[Math.floor(n/2)]+1),num((s[0]+s[n-1])/2)],`On trie : ${s.join(", ")}. ${n%2?`n impair : la valeur du milieu est ${num(med)}.`:`n pair : moyenne des deux valeurs du milieu (${s[n/2-1]} et ${s[n/2]}) = ${num(med)}.`} Piège : ne pas prendre le milieu de la liste non triée.`);
  return mk("PS",`What is the mean of the data: ${d.join(", ")}?`,num(mean),[num(med),num(mean+1),num(d.reduce((a,b)=>a+b,0)/(n-1)),num((s[0]+s[n-1])/2)],`Somme = ${d.reduce((a,b)=>a+b,0)}, n = ${n}, moyenne = ${num(mean)}.`)});
G.PS.push(function(){ // dénombrement
  const n=ri(5,10),k=ri(2,4);
  if(R()<.5)return mk("PS",`In how many ways can a committee of ${k} people be chosen from ${n} people?`,num(C(n,k)),[num(C(n,k)*fact(k)),num(Math.pow(n,k)),num(n*k),num(C(n,k-1))],`L'ordre ne compte pas : C(${n},${k}) = ${n}!/(${k}!·${n-k}!) = ${C(n,k)}.`);
  return mk("PS",`In how many ways can a president, a secretary${k>2?", a treasurer":""}${k>3?" and a spokesperson":""} be chosen from ${n} people (one person per role)?`,num(C(n,k)*fact(k)),[num(C(n,k)),num(Math.pow(n,k)),num(fact(n)),num(n*k)],`L'ordre compte (rôles différents) : ${Array.from({length:k},(_,i)=>n-i).join(" × ")} = ${C(n,k)*fact(k)}.`)});
G.PS.push(function(){ // corrélation
  const r=pk([0.3,0.5,0.6,0.8,0.9]),a=pk([2,3,-2,-1,5]),b=ri(-4,4);
  return mk("PS",`corr(X, Y) = ${r}. What is corr(${num(a)}X ${b<0?"−":"+"} ${Math.abs(b)}, Y)?`,num(a>0?r:-r),[num(a>0?-r:r),num(a*r),num(a*a*r),"0"],`La corrélation ne dépend pas de l'échelle ni du décalage, seulement du signe du facteur : ${a>0?"facteur positif, elle reste "+r:"facteur négatif, elle devient "+num(-r)}.`)});

/* ======================= ANALYSE & OPTIMISATION ======================= */
G.AN.push(function(){ // dérivée de polynôme
  const a=ri(-3,4)||1,b=ri(-4,4),c=ri(-5,5),d=ri(-5,5),x=ri(-2,3),f=X=>a*X**3+b*X*X+c*X+d,fp=3*a*x*x+2*b*x+c;
  return mk("AN",`f(x) = ${lin([a,b,c],["x³","x²","x"])} ${d<0?"−":"+"} ${Math.abs(d)}. What is f′(${num(x)})?`,num(fp),[num(f(x)),num(6*a*x+2*b),num(a*x*x+b*x+c),num(fp+c)],`f′(x) = ${lin([3*a,2*b,c],["x²","x",""])}. En x = ${num(x)} : ${num(fp)}.`)});
G.AN.push(function(){ // règle de la chaîne
  const n=pk([2,3]),a=pk([2,3,-2]),b=ri(-3,3),x=ri(-1,2),u=a*x+b,ans=n*a*Math.pow(u,n-1);
  return mk("AN",`f(x) = (${lin([a],["x"])} ${b<0?"−":"+"} ${Math.abs(b)})^${n}. What is f′(${num(x)})?`,num(ans),[num(n*Math.pow(u,n-1)),num(a*Math.pow(u,n)),num(Math.pow(u,n)),num(n*a*Math.pow(u,n))],`Règle de la chaîne : f′(x) = ${n} × (${lin([a],["x"])} ${b<0?"−":"+"} ${Math.abs(b)})^${n-1} × ${pn(a)}. En x = ${num(x)} : ${n} × ${pn(u)}^${n-1} × ${pn(a)} = ${num(ans)}. Piège : oublier le facteur ${pn(a)} (dérivée de l'intérieur).`)});
G.AN.push(function(){ // minimum d'une parabole
  const a=pk([1,2,3]),h=ri(-4,4),k=ri(-6,6),b=-2*a*h,c=a*h*h+k;
  return mk("AN",`What is the minimum value of f(x) = ${lin([a,b],["x²","x"])} ${c<0?"−":"+"} ${Math.abs(c)}?`,num(k),[num(c),num(h),num(a*h*h+b*(-h)+c),num(-k)],`f′(x) = ${lin([2*a,b],["x",""])} = 0 ⇒ x = ${num(h)}. f″ = ${2*a} > 0 : c'est un minimum. f(${num(h)}) = ${num(k)}.`)});
G.AN.push(function(){ // descente de gradient
  const a=pk([1,2]),h=ri(-2,3),x0=ri(-3,5),eta=pk([0.1,0.25,0.5,0.05]),g=2*a*(x0-h),x1=x0-eta*g;
  if(x0===h)return G.AN[2]();
  return mk("AN",`One step of gradient descent on f(x) = ${a===1?"":a}${h===0?"x":`(x ${h<0?"+":"−"} ${Math.abs(h)})`}² from x₀ = ${num(x0)} with learning rate η = ${eta}. What is x₁?`,num(x1),[num(x0+eta*g),num(x0-g),num(x0-eta*(x0-h)),num(h)],`f′(x) = ${2*a}(x ${h<0?"+":"−"} ${Math.abs(h)}), f′(${num(x0)}) = ${num(g)}. x₁ = x₀ − η f′(x₀) = ${num(x0)} − ${eta} × ${pn(g)} = ${num(x1)}.`)});
G.AN.push(function(){ // gradient 2 variables
  const a=ri(1,3),b=ri(-2,3)||1,c=ri(1,3)*pk([1,-1]),x=ri(-2,2),y=ri(-2,2),gx=2*a*x*y+c,gy=a*x*x+2*b*y,P=(u,v)=>`(${num(u)}, ${num(v)})`;
  return mk("AN",`f(x, y) = ${lin([a,b,c],["x²y","y²","x"])}. What is ∇f(${num(x)}, ${num(y)})?`,P(gx,gy),[P(gy,gx),P(2*a*x*y,a*x*x),P(2*a*x+c,2*b*y),P(gx,a*x*x+b*y)],`∂f/∂x = ${2*a}xy + ${pn(c)} (y constant) → ${num(gx)} ; ∂f/∂y = ${a}x² + ${2*b}y (x constant) → ${num(gy)}.`)});
G.AN.push(function(){ // intégrale
  const m=pk([1,2,3]),a=pk([3,6,-3]),b=pk([2,4,-2,0]),c=ri(-3,4),F=X=>a*X**3/3+b*X*X/2+c*X,ans=F(m);
  return mk("AN",`Compute ∫₀^${m} (${lin([a,b,c],["x²","x",""])}) dx.`,num(ans),[num(a*m**3+b*m*m+c*m),num(2*a*m+b),num(a*m*m+b*m+c),num(ans+m)],`Primitive : F(x) = ${lin([a/3,b/2,c],["x³","x²","x"])}. F(${m}) − F(0) = ${num(ans)}.`)});
G.AN.push(function(){ // série géométrique
  let p,q;do{p=ri(1,3);q=ri(p+1,p+4)}while(gcd(p,q)>1);const st=ri(0,1),ans=st?fr(p,q-p):fr(q,q-p);
  return mk("AN",`Compute the sum Σ (from k = ${st} to ∞) of (${p}/${q})ᵏ.`,ans,[st?fr(q,q-p):fr(p,q-p),fr(q-p,q),fr(p,q),"The series diverges"],`Série géométrique de raison r = ${p}/${q} (|r| < 1, elle converge). ${st?"Elle commence à r¹ : somme = r/(1 − r)":"Elle commence à r⁰ = 1 : somme = 1/(1 − r)"} = ${ans}.`)});
G.AN.push(function(){ // trigonométrie
  const A=[[0,"0"],[30,"π/6"],[45,"π/4"],[60,"π/3"],[90,"π/2"],[120,"2π/3"],[135,"3π/4"],[150,"5π/6"],[180,"π"],[210,"7π/6"],[240,"4π/3"],[270,"3π/2"],[300,"5π/3"],[315,"7π/4"],[330,"11π/6"]];
  const S=v=>{const t=Math.round(v*1000)/1000,m={0:"0",1:"1",0.5:"1/2",0.707:"√2/2",0.866:"√3/2",1.732:"√3",0.577:"√3/3"};const k=m[Math.abs(t)];return t<0?"−"+k:k};
  let a,f,val;do{a=pk(A);f=pk(["sin","cos","tan"]);const r=a[0]*Math.PI/180;val=f==="sin"?Math.sin(r):f==="cos"?Math.cos(r):Math.tan(r)}while(f==="tan"&&(a[0]===90||a[0]===270));
  const ans=S(val),pool=["0","1","−1","1/2","−1/2","√2/2","−√2/2","√3/2","−√3/2","√3","√3/3","−√3"].filter(x=>x!==ans);
  return mk("AN",`What is the exact value of ${f}(${a[1]})?`,ans,shufR(pool),`${a[1]} = ${a[0]}°. Sur le cercle trigonométrique, on se ramène à l'angle de référence et on regarde le signe dans le quadrant : ${f}(${a[0]}°) = ${ans}.`)});
G.AN.push(function(){ // limites
  const a=ri(2,5),b=ri(2,5),v=ri(0,2);
  if(v===0)return mk("AN",`Compute lim (x→0) sin(${a}x) / (${b}x).`,fr(a,b),[fr(b,a),"0","1","∞"],`sin(u) ≈ u près de 0, donc sin(${a}x) ≈ ${a}x et la limite vaut ${a}/${b} = ${fr(a,b)}.`);
  if(v===1)return mk("AN",`Compute lim (x→0) (e^(${a}x) − 1) / (${b}x).`,fr(a,b),[fr(b,a),"0","1","∞"],`e^u − 1 ≈ u près de 0, donc la limite vaut ${a}/${b} = ${fr(a,b)} (ou L'Hôpital : ${a}e^(${a}x)/${b} → ${fr(a,b)}).`);
  return mk("AN",`Compute lim (x→0) (1 − cos(${a}x)) / x².`,fr(a*a,2),[fr(a,2),num(a*a),"0","1/2"],`1 − cos(u) ≈ u²/2, donc 1 − cos(${a}x) ≈ ${a*a}x²/2 et la limite vaut ${fr(a*a,2)}.`)});
G.AN.push(function(){ // nature d'un point critique
  let a,b,c,D;do{a=ri(-3,3);b=ri(-4,4);c=ri(-3,3);D=4*a*c-b*b}while(!a||!c||D===0);
  const ans=D<0?"A saddle point":a>0?"A local minimum":"A local maximum";
  return mk("AN",`For f(x, y) = ${lin([a,b,c],["x²","xy","y²"])}, the point (0, 0) is:`,ans,["A local minimum","A local maximum","A saddle point","Not a critical point"].filter(x=>x!==ans),`∇f(0,0) = 0. Hessienne = ${mx([[2*a,b],[b,2*c]])}, det = ${num(D)}. ${D<0?"det < 0 → point selle.":"det > 0 et f_xx = "+num(2*a)+(a>0?" > 0 → minimum.":" < 0 → maximum.")}`)});

/* ======================= MACHINE LEARNING ======================= */
G.ML.push(function(){ // métriques
  let TP,FP,FN,TN,m;do{TP=ri(10,60);FP=ri(5,40);FN=ri(5,40);TN=ri(20,120);const P=TP/(TP+FP),Rc=TP/(TP+FN);m={precision:P,recall:Rc,accuracy:(TP+TN)/(TP+FP+FN+TN),"F1-score":2*P*Rc/(P+Rc)}}while(new Set(Object.values(m).map(x=>x.toFixed(2))).size<4);
  const w=pk(Object.keys(m)),f=x=>x.toFixed(2);
  return mk("ML",`A classifier gives TP = ${TP}, FP = ${FP}, FN = ${FN}, TN = ${TN}. What is its ${w}? (rounded)`,f(m[w]),Object.keys(m).filter(k=>k!==w).map(k=>f(m[k])),`Precision = TP/(TP+FP) = ${TP}/${TP+FP} = ${f(m.precision)} ; Recall = TP/(TP+FN) = ${TP}/${TP+FN} = ${f(m.recall)} ; Accuracy = (TP+TN)/total = ${TP+TN}/${TP+FP+FN+TN} = ${f(m.accuracy)} ; F1 = 2PR/(P+R) = ${f(m["F1-score"])}.`)});
G.ML.push(function(){ // nombre de paramètres
  const L=[pk([4,8,10,16,20,32]),pk([3,5,8,10,16,64]),pk([1,2,3,10])];if(R()<.4)L.splice(2,0,pk([4,6,8,12]));
  let W=0,B=0;for(let i=0;i<L.length-1;i++){W+=L[i]*L[i+1];B+=L[i+1]}
  return mk("ML",`A fully connected network has layer sizes ${L.join(" → ")} (input → … → output), with biases. How many trainable parameters does it have?`,num(W+B),[num(W),num(W+B+L[0]),num(L.reduce((a,b)=>a+b,0)),num(W+L.length-1)],`Couche n → m : n×m poids + m biais. ${L.slice(0,-1).map((n,i)=>`${n}×${L[i+1]} + ${L[i+1]}`).join(" ; ")}. Total = ${W} poids + ${B} biais = ${W+B}.`)});
G.ML.push(function(){ // taille de sortie conv
  let n,k,p,s,o;do{n=pk([28,32,64,224,30]);k=pk([3,5,7]);p=pk([0,1,2]);s=pk([1,2]);o=(n-k+2*p)/s+1}while(!Number.isInteger(o));
  return mk("ML",`A convolution layer receives a ${n}×${n} input, with a ${k}×${k} kernel, padding ${p} and stride ${s}. What is the output height/width?`,num(o),[num(n-k+1),num((n-k)/s),num(n-k+2*p+1),num(o+1)],`Sortie = (n − k + 2p)/s + 1 = (${n} − ${k} + ${2*p})/${s} + 1 = ${num(o)}.`)});
G.ML.push(function(){ // Gini / entropie
  const c=pk([[3,1],[2,2],[6,2],[4,0],[5,5],[1,3],[9,1],[7,3]]),n=c[0]+c[1],p=c.map(x=>x/n),gini=1-p[0]*p[0]-p[1]*p[1],H=-p.reduce((s,x)=>s+(x?x*Math.log2(x):0),0),f=x=>num(Math.round(x*1000)/1000);
  if(R()<.5)return mk("ML",`A decision-tree node contains ${c[0]} samples of class A and ${c[1]} of class B. What is its Gini impurity?`,f(gini),[f(H),f(p[0]*p[1]),f(1-p[0]),f(gini/2)],`Gini = 1 − Σpᵢ² = 1 − (${f(p[0])}² + ${f(p[1])}²) = ${f(gini)}. (0 = nœud pur, 0,5 = mélange 50/50.)`);
  return mk("ML",`A decision-tree node contains ${c[0]} samples of class A and ${c[1]} of class B. What is its entropy (base 2)?`,f(H),[f(gini),f(1-H),f(p[0]*p[1]),f(Math.abs(p[0]-p[1]))],`H = −Σ pᵢ log₂ pᵢ avec p = (${f(p[0])}, ${f(p[1])}) → ${f(H)}. (0 = pur, 1 = mélange 50/50.)`)});
G.ML.push(function(){ // sigmoïde / entropie croisée
  if(R()<.5){const w=pk([1,2,-1,0.5]),b=pk([-2,-1,0,1]),x=pk([-1,0,1,2,3]),z=w*x+b,s=1/(1+Math.exp(-z)),f=v=>v.toFixed(2);
    return mk("ML",`Logistic regression with w = ${num(w)} and b = ${num(b)}. For x = ${num(x)}, what is the predicted probability P(y = 1 | x)?`,f(s),[f(1-s),num(z),f(Math.max(0,z)),"1.00"],`z = wx + b = ${num(z)}. p = σ(z) = 1/(1 + e^(−z)) ≈ ${f(s)}. ${z===0?"σ(0) = 0,5 : le point est sur la frontière.":z>0?"z > 0 donc p > 0,5 : classe 1.":"z < 0 donc p < 0,5 : classe 0."}`)}
  const p=pk([0.9,0.8,0.5,0.2,0.1]),y=pk([0,1]),L=-(y?Math.log(p):Math.log(1-p)),f=v=>v.toFixed(3);
  return mk("ML",`Binary cross-entropy: the true label is y = ${y} and the model predicts p = P(y = 1) = ${p}. What is the loss (natural log)?`,f(L),[f(-(y?Math.log(1-p):Math.log(p))),f(Math.pow(y-p,2)),f(Math.abs(y-p)),f(L*2)],`L = −[y ln p + (1 − y) ln(1 − p)] = −ln(${y?p:num(1-p)}) ≈ ${f(L)}. Plus la probabilité donnée à la bonne classe est faible, plus la perte est grande.`)});
G.ML.push(function(){ // MSE / MAE
  const y=[ri(1,9),ri(1,9),ri(1,9),ri(1,9)],e=[pk([-2,-1,0,1,2]),pk([-1,0,1,2,3]),pk([-3,-1,0,2]),pk([-2,0,1,2])],yh=y.map((v,i)=>v+e[i]),mse=e.reduce((s,x)=>s+x*x,0)/4,mae=e.reduce((s,x)=>s+Math.abs(x),0)/4;
  if(mse===mae)return G.ML[0]();
  const w=R()<.6;
  return mk("ML",`True values y = (${y.join(", ")}), predictions ŷ = (${yh.join(", ")}). What is the ${w?"mean squared error (MSE)":"mean absolute error (MAE)"}?`,num(w?mse:mae),[num(w?mae:mse),num(e.reduce((s,x)=>s+x,0)/4),num((w?mse:mae)*4),num(Math.sqrt(mse))],`Erreurs : ${e.map(num).join(", ")}. MSE = (${e.map(x=>x*x).join(" + ")})/4 = ${num(mse)} ; MAE = (${e.map(Math.abs).join(" + ")})/4 = ${num(mae)}.`)});
G.ML.push(function(){ // itérations
  const N=pk([1000,2000,6000,12800,50000]),B=pk([32,50,100,200,64].filter(b=>N%b===0)),E=pk([3,5,10]);
  return mk("ML",`A dataset has ${N} examples. Training uses mini-batches of size ${B} for ${E} epochs. How many weight updates are performed?`,num(N/B*E),[num(N*E),num(N/B),num(E*B),num(N*E/B/E+E)],`1 epoch = un passage sur toutes les données = ${N}/${B} = ${N/B} mises à jour. Sur ${E} epochs : ${N/B*E}.`)});
G.ML.push(function(){ // k-means 1D
  for(let t=0;t<50;t++){const a=[ri(0,4),ri(0,4),ri(1,5)],b=[ri(9,13),ri(9,14),ri(10,15)],pts=a.concat(b).sort((x,y)=>x-y);if(new Set(pts).size<6)continue;
    const c1=pts[0],c2=pts[1],cl1=pts.filter(p=>Math.abs(p-c1)<Math.abs(p-c2)),cl2=pts.filter(p=>Math.abs(p-c2)<Math.abs(p-c1));if(cl1.length+cl2.length<6)continue;
    const m=arr=>arr.reduce((s,x)=>s+x,0)/arr.length,n1=m(cl1),n2=m(cl2),P=(u,v)=>`(${num(u)}, ${num(v)})`,g1=m(pts.slice(0,3)),g2=m(pts.slice(3));
    if(Math.abs(n1-g1)<1e-9)continue;
    return mk("ML",`k-means (k = 2) on the 1-D points ${pts.join(", ")}, with initial centroids c₁ = ${c1} and c₂ = ${c2}. After ONE iteration (assignment + update), what are the new centroids?`,P(n1,n2),[P(g1,g2),P(c1,c2),P(m(pts),m(pts)),P(n1,m(pts))],`Affectation : chaque point va au centre le plus proche → {${cl1.join(", ")}} et {${cl2.join(", ")}}. Mise à jour : moyennes = ${num(n1)} et ${num(n2)}. (Il faudrait une 2e itération pour arriver à ${P(g1,g2)}.)`)}
  return G.ML[6]()});

/* ======================= PROGRAMMATION (Python) ======================= */
G.PR.push(function(){ // boucle + modulo
  const a=ri(0,3),b=ri(8,15),st=pk([1,1,2]),m=pk([2,3,5]);let s=0;const kept=[];for(let i=a;i<b;i+=st)if(i%m===0){s+=i;kept.push(i)}
  const incl=s+((b-a)%st===0&&b%m===0?b:0);
  return mk("PR",`What does this Python code print?`,num(s),[num(incl),num(kept.length),num(s-(kept[kept.length-1]||1)),num(s+m)],`range(${a}, ${b}${st>1?", "+st:""}) s'arrête AVANT ${b}. Valeurs retenues (multiples de ${m}) : ${kept.join(", ")||"aucune"} → total = ${s}.`,
  `total = 0\nfor i in range(${a}, ${b}${st>1?", "+st:""}):\n    if i % ${m} == 0:\n        total += i\nprint(total)`)});
G.PR.push(function(){ // while division entière
  const N=ri(20,200),d=pk([2,3]);let n=N,c=0;const tr=[N];while(n>1){n=Math.floor(n/d);c++;tr.push(n)}
  return mk("PR",`What does this Python code print?`,num(c),[num(c+1),num(c-1),num(Math.floor(N/d)),num(n)],`n prend les valeurs ${tr.join(" → ")} : la boucle tourne ${c} fois. (C'est ≈ log${d==2?"₂":"₃"}(${N}) : complexité O(log n).)`,
  `n = ${N}\ncount = 0\nwhile n > 1:\n    n = n // ${d}\n    count += 1\nprint(count)`)});
G.PR.push(function(){ // slicing
  const L=Array.from({length:7},()=>ri(1,30)),v=ri(0,3),P=a=>"["+a.join(", ")+"]";
  if(v===0){const a=ri(1,3),b=ri(4,6);return mk("PR","What does this Python code print?",P(L.slice(a,b)),[P(L.slice(a,b+1)),P(L.slice(a-1,b)),P(L.slice(a+1,b+1)),P(L.slice(a-1,b-1))],`lst[${a}:${b}] prend les indices ${a} à ${b-1} (la borne de fin est exclue, et on compte à partir de 0).`,`lst = ${P(L)}\nprint(lst[${a}:${b}])`)}
  if(v===1){const k=ri(1,3);return mk("PR","What does this Python code print?",num(L[L.length-k]),[num(L[L.length-k-1]),num(L[k]),num(L[k-1]),num(L[L.length-k+1]??L[0])].filter(x=>x!==num(L[L.length-k])),`Un indice négatif compte depuis la fin : lst[-1] est le dernier élément, lst[-${k}] est le ${k}e en partant de la fin → ${L[L.length-k]}.`,`lst = ${P(L)}\nprint(lst[-${k}])`)}
  if(v===2)return mk("PR","What does this Python code print?",P(L.slice().reverse().slice(0,3)),[P(L.slice(0,3)),P(L.slice(-3)),P(L.slice(-3).reverse().reverse()),P(L.slice(1,4).reverse())],`lst[::-1] renverse la liste, puis [:3] garde les 3 premiers éléments de la liste renversée.`,`lst = ${P(L)}\nprint(lst[::-1][:3])`);
  return mk("PR","What does this Python code print?",P(L.filter((_,i)=>i%2===0)),[P(L.filter((_,i)=>i%2===1)),P(L.slice(0,4)),P(L.filter(x=>x%2===0)),P(L.slice(0,2))],`lst[::2] prend un élément sur deux à partir de l'indice 0 (indices 0, 2, 4, 6).`,`lst = ${P(L)}\nprint(lst[::2])`)});
G.PR.push(function(){ // récursion
  const v=ri(0,2);
  if(v===0){const n=ri(5,8),f=[1,1];for(let i=2;i<=n;i++)f[i]=f[i-1]+f[i-2];return mk("PR","What does this Python code print?",num(f[n]),[num(f[n-1]),num(f[n+1]||f[n]+f[n-1]),num(n*2),num(f[n]+1)],`f(0) = f(1) = 1 puis f(n) = f(n−1) + f(n−2) : ${f.join(", ")}. Donc f(${n}) = ${f[n]}.`,`def f(n):\n    if n <= 1:\n        return 1\n    return f(n - 1) + f(n - 2)\n\nprint(f(${n}))`)}
  if(v===1){const n=ri(100,9999),s=String(n).split("").reduce((a,b)=>a+ +b,0);return mk("PR","What does this Python code print?",num(s),[num(String(n).length),num(n%10),num(s+1),num(Math.floor(n/10))],`g additionne le dernier chiffre (n % 10) puis recommence avec n // 10 : c'est la somme des chiffres de ${n} = ${s}.`,`def g(n):\n    if n == 0:\n        return 0\n    return n % 10 + g(n // 10)\n\nprint(g(${n}))`)}
  const b=pk([2,3]),e=ri(3,6);return mk("PR","What does this Python code print?",num(Math.pow(b,e)),[num(b*e),num(Math.pow(b,e-1)),num(Math.pow(e,b)),num(Math.pow(b,e+1))],`p(b, e) = b × p(b, e−1) avec p(b, 0) = 1 : c'est la puissance ${b}^${e} = ${Math.pow(b,e)}.`,`def p(b, e):\n    if e == 0:\n        return 1\n    return b * p(b, e - 1)\n\nprint(p(${b}, ${e}))`)});
G.PR.push(function(){ // pile / file
  const st=[],out=[],ops=[];let c=1;for(let i=0;i<7;i++){if(st.length&&R()<.4){out.push(st.pop());ops.push("pop()")}else{st.push(c);ops.push(`push(${c})`);c++}}
  if(!out.length){out.push(st.pop());ops.push("pop()")}
  const isQ=R()<.4,P=a=>"["+a.join(", ")+"]";
  if(isQ){const q=[],o2=[];ops.forEach(o=>{if(o==="pop()")o2.push(q.shift());else q.push(+o.match(/\d+/)[0])});
    return mk("PR",`A QUEUE (FIFO) receives these operations in order: ${ops.map(o=>o==="pop()"?"dequeue()":o.replace("push","enqueue")).join(", ")}. In which order are elements removed?`,P(o2),[P(out),P(o2.slice().reverse()),P(o2.map(x=>x+1)),P(o2.slice(1).concat(o2[0]))],`File = premier arrivé, premier sorti : chaque dequeue retire le plus ancien élément encore présent → ${P(o2)}.`)}
  return mk("PR",`A STACK (LIFO) receives these operations in order: ${ops.join(", ")}. In which order are elements popped?`,P(out),[P(out.slice().sort((a,b)=>a-b)),P(out.slice().reverse()),P(out.map(x=>x+1)),P(out.slice(1).concat(out[0]))],`Pile = dernier arrivé, premier sorti : chaque pop retire le sommet → ${P(out)}. Il reste ${P(st)} dans la pile.`)});
G.PR.push(function(){ // boucles imbriquées
  const n=ri(4,9),v=ri(0,2);let cnt=0,code;
  if(v===0){for(let i=0;i<n;i++)for(let j=i;j<n;j++)cnt++;code=`for i in range(n):\n    for j in range(i, n):\n        count += 1`}
  else if(v===1){for(let i=0;i<n;i++)for(let j=0;j<i;j++)cnt++;code=`for i in range(n):\n    for j in range(i):\n        count += 1`}
  else{for(let i=1;i<n;i*=2)for(let j=0;j<n;j++)cnt++;code=`i = 1\nwhile i < n:\n    for j in range(n):\n        count += 1\n    i *= 2`}
  return mk("PR","What does this Python code print?",num(cnt),[num(n*n),num(n*(n+1)/2===cnt?n*(n-1)/2:n*(n+1)/2),num(cnt+n),num(n)],v===2?`i prend ${(()=>{const a=[];for(let i=1;i<n;i*=2)a.push(i);return a.join(", ")})()} (doublé à chaque tour) et la boucle intérieure fait ${n} tours à chaque fois → ${cnt}. Complexité O(n log n).`:`Pour chaque i, la boucle intérieure fait ${v===0?"n − i":"i"} tours : ${v===0?"n + (n−1) + … + 1 = n(n+1)/2":"0 + 1 + … + (n−1) = n(n−1)/2"} = ${cnt} pour n = ${n}.`,`n = ${n}\ncount = 0\n${code}\nprint(count)`)});
G.PR.push(function(){ // recherche dichotomique
  const N=pk([15,31,63,100,500,1000,4096,10**6]),ans=Math.floor(Math.log2(N))+1;
  return mk("PR",`What is the maximum number of comparisons a binary search needs on a sorted array of ${N.toLocaleString("en-US")} elements?`,num(ans),[num(Math.ceil(N/2)),num(N),num(ans*2),num(Math.round(Math.sqrt(N)))],`À chaque comparaison on garde la moitié : il faut ⌊log₂ ${N}⌋ + 1 = ${ans} comparaisons au pire. C'est O(log n).`)});
G.PR.push(function(){ // dictionnaire / chaînes
  const v=ri(0,2);
  if(v===0){const w=pk(["banana","mississippi","abracadabra","letter","balloon"]),ch=pk(w.split("")),cnt=w.split(ch).length-1;
    return mk("PR","What does this Python code print?",num(cnt),[num(cnt+1),num(w.length),num(new Set(w).size),num(w.indexOf(ch))],`Le dictionnaire compte les occurrences de chaque lettre ; '${ch}' apparaît ${cnt} fois dans "${w}".`,`counts = {}\nfor ch in "${w}":\n    counts[ch] = counts.get(ch, 0) + 1\nprint(counts["${ch}"])`)}
  if(v===1){const w=pk(["python","machine","learning","network","gradient"]),a=ri(1,3),b=ri(4,6);
    return mk("PR","What does this Python code print?",w.slice(a,b).toUpperCase(),[w.slice(a,b+1).toUpperCase(),w.slice(a-1,b).toUpperCase(),w.slice(a,b),w.slice(a+1,b+1).toUpperCase()],`s[${a}:${b}] prend les caractères d'indices ${a} à ${b-1} (on commence à 0) : "${w.slice(a,b)}", puis .upper() met en majuscules.`,`s = "${w}"\nprint(s[${a}:${b}].upper())`)}
  const L=Array.from({length:6},()=>ri(1,6));const sq=[...new Set(L.filter(x=>x%2===0).map(x=>x*x))].length;
  return mk("PR","What does this Python code print?",num(sq),[num(L.filter(x=>x%2===0).length),num(new Set(L).size),num(L.length),num(sq+1)],`On garde les pairs de ${"["+L.join(", ")+"]"} : ${L.filter(x=>x%2===0).join(", ")||"aucun"}, on les met au carré, puis le set supprime les doublons → ${sq} élément(s).`,`lst = [${L.join(", ")}]\nresult = {x * x for x in lst if x % 2 == 0}\nprint(len(result))`)});

/* ============ Formats tirés des exemples du guide officiel MBZUAI 2026 ============ */
// Ajoute q.why : pour chaque mauvaise option, la raison de l'erreur (clé = texte de l'option)
function withWhy(q,reasons){q.why={};q.o.forEach((s,i)=>{if(i!==q.a&&reasons[s])q.why[i]=reasons[s]});return q}
const linT=(cs,vs)=>{let s="";cs.forEach((c,i)=>{if(c===0)return;const t=(Math.abs(c)===1?"":Math.abs(c)+" ")+vs[i];s+=s?(c<0?" − ":" + ")+t:(c<0?"−":"")+t});return s||"0"};

G.AN.push(function(){ // système trigonométrique : tester les réponses
  const SA=[["0",0],["π/2",1]],CB=[["0",1],["π/2",0],["π",-1]],TG=[["0",0],["π/4",1]],V=["sin α","cos β","tan γ"];
  let M;do{M=[0,1,2].map(()=>[ri(-3,6),ri(-3,6),ri(-3,6)])}while(det3(M)===0||M.some(r=>r.filter(x=>x!==0).length<2));
  const a=pk(SA),b=pk(CB),g=pk(TG),val=t=>[t[0][1],t[1][1],t[2][1]],T=t=>`(${t[0][0]}, ${t[1][0]}, ${t[2][0]})`;
  const v=val([a,b,g]),rhs=M.map(r=>r[0]*v[0]+r[1]*v[1]+r[2]*v[2]);
  const others=[];for(const x of SA)for(const y of CB)for(const z of TG)if(x!==a||y!==b||z!==g)others.push([x,y,z]);
  const reasons={};
  others.forEach(t=>{const w=val(t);const i=M.findIndex((r,k)=>r[0]*w[0]+r[1]*w[1]+r[2]*w[2]!==rhs[k]);const got=M[i][0]*w[0]+M[i][1]*w[1]+M[i][2]*w[2];
    reasons[T(t)]=`Avec ${T(t)} : sin α = ${num(w[0])}, cos β = ${num(w[1])}, tan γ = ${num(w[2])}. L'équation ${i+1} donne ${num(got)} au lieu de ${num(rhs[i])}.`});
  const code=M.map((r,i)=>`${linT(r,V)} = ${num(rhs[i])}`).join("\n");
  const check=M.map((r,i)=>`éq. ${i+1} : ${r.map((c,j)=>pn(c)+"×"+pn(v[j])).join(" + ")} = ${num(rhs[i])} ✓`).join(" ; ");
  return withWhy(mk("AN","Find angles (α, β, γ) such that the three equations below hold.",T([a,b,g]),shufR(others).map(T),
    `Ne résous pas le système : teste les réponses proposées. Avec ${T([a,b,g])} : sin α = ${num(v[0])}, cos β = ${num(v[1])}, tan γ = ${num(v[2])}. ${check}. Une seule équation fausse suffit à éliminer une option.`,code),reasons);
});

G.PS.push(function(){ // tirage sans remise : k-ième boule (symétrie)
  const r=ri(3,7),b=ri(2,5),n=r+b,second=R()<.65,kth=second?"second":"third";
  const ans=fr(r,n),reasons={};
  reasons[fr(r-1,n)]=`Ce calcul ne correspond à aucun cas : le haut baisse sans que le bas baisse.`;
  reasons[fr(r-1,n-1)]=`Tu as supposé que la première boule était rouge. On ne connaît pas sa couleur : il faut tenir compte des deux cas.`;
  reasons[fr(r*(r-1),n*(n-1))]=`C'est la probabilité que les deux premières boules soient rouges, pas seulement la ${second?"deuxième":"troisième"}.`;
  reasons[fr(b,n)]=`C'est la probabilité de tirer une boule bleue.`;
  reasons[fr(r,n-1)]=`Le dénominateur a baissé de 1 comme si on savait quelle boule est sortie. Sans information, la symétrie donne ${r}/${n}.`;
  return withWhy(mk("PS",`A bag contains ${r} red and ${b} blue balls. Balls are drawn one after another without replacement. What is the probability that the ${kth} ball drawn is red?`,ans,shufR([fr(r-1,n-1),fr(r*(r-1),n*(n-1)),fr(b,n),fr(r,n-1),fr(r-1,n)]),
    `Astuce de symétrie : tant qu'on ne sait rien des tirages précédents, chaque position a la même chance d'être rouge que la première : ${r}/${n} = ${ans}. Vérification pour la 2e boule : ${r}/${n} × ${r-1}/${n-1} + ${b}/${n} × ${r}/${n-1} = ${fr(r*(r-1)+b*r,n*(n-1))} = ${ans}.`),reasons);
});

G.PR.push(function(){ // pseudo-code : while et break, que s'affiche-t-il ?
  const N=ri(5,12),S=m=>m*(m+1)/2,v=ri(0,3);
  const V=[
   [`sum = 0\ncounter = 1\nwhile (true)\n    sum = sum + counter\n    if (counter = ${N})\n        break\n    else\n        counter = counter + 1\n    end if\nend while\nprint (sum)`,S(N),`On ajoute d'abord, puis on teste : au passage où counter = ${N}, on ajoute encore ${N} avant le break.`],
   [`sum = 0\ncounter = 1\nwhile (true)\n    if (counter = ${N})\n        break\n    end if\n    sum = sum + counter\n    counter = counter + 1\nend while\nprint (sum)`,S(N-1),`Le test vient avant l'ajout : quand counter vaut ${N}, on sort sans l'ajouter.`],
   [`sum = 0\ncounter = 1\nwhile (counter < ${N})\n    sum = sum + counter\n    counter = counter + 1\nend while\nprint (sum)`,S(N-1),`La condition counter < ${N} devient fausse dès que counter vaut ${N} : ${N} n'est jamais ajouté.`],
   [`sum = 0\ncounter = 0\nwhile (counter < ${N})\n    counter = counter + 1\n    sum = sum + counter\nend while\nprint (sum)`,S(N),`On augmente counter avant d'ajouter : il prend les valeurs 1 à ${N}, toutes ajoutées.`]
  ];
  const [code,ans,how]=V[v],reasons={};
  reasons[num(S(N))]=`Tu as compté le dernier tour. Ici ${N} n'est jamais ajouté : regarde l'ordre entre le test et l'ajout.`;
  reasons[num(S(N-1))]=`Tu as oublié le dernier ajout : la valeur ${N} est bien ajoutée avant que la boucle s'arrête.`;
  reasons[num(S(N+1))]=`Un tour de trop : la boucle ne va jamais jusqu'à ${N+1}.`;
  reasons["0"]=`La boucle s'exécute bien : la condition est vraie au départ (ou c'est while (true)).`;
  return withWhy(mk("PR",'What does this pseudocode print? (Inside a condition, "=" means "is equal to".)',num(ans),[S(N),S(N-1),S(N+1),0].filter(x=>x!==ans).map(num),
    `${how} Résultat : 1 + … + ${ans===S(N)?N:N-1} = ${num(ans)}. Méthode : regarde seulement les deux derniers tours, c'est là que se cache l'erreur d'une unité.`,code),reasons);
});

G.PR.push(function(){ // pseudo-code : quelle boucle while équivaut à la boucle for ?
  const N=pk([10,20,50,100]),C="sum = 0; counter = 1; ";
  const good=pk([`${C}while (counter ≤ ${N}) { sum = sum + counter; counter = counter + 1 }`,`${C}while (true) { sum = sum + counter; if (counter = ${N}) break; counter = counter + 1 }`]);
  const bad={};
  bad[`${C}while (counter < ${N}) { sum = sum + counter; counter = counter + 1 }`]=`La condition counter < ${N} arrête la boucle avant d'ajouter ${N} : elle calcule 1 + … + ${N-1}.`;
  bad[`${C}while (true) { if (counter = ${N}) break; sum = sum + counter; counter = counter + 1 }`]=`Le break arrive avant l'ajout : ${N} n'est pas ajouté, on obtient 1 + … + ${N-1}.`;
  bad[`${C}while (counter = ${N}) { sum = sum + counter; counter = counter + 1 }`]=`Au départ counter vaut 1, donc « counter = ${N} » est faux : la boucle ne tourne jamais et affiche 0.`;
  bad[`${C}while (counter ≤ ${N}) { counter = counter + 1; sum = sum + counter }`]=`counter augmente avant l'ajout : on additionne 2 + … + ${N+1} au lieu de 1 + … + ${N}.`;
  bad[`${C}while (counter ≤ ${N}) { sum = sum + counter }`]=`counter n'augmente jamais : la boucle ne s'arrête pas (boucle infinie).`;
  return withWhy(mk("PR",`Which WHILE loop prints the same value as this FOR loop (each option then runs print(sum))?`,good,shufR(Object.keys(bad)),
    `La boucle FOR additionne 1 + 2 + … + ${N} = ${N*(N+1)/2}. La bonne boucle doit (1) commencer à 1, (2) ajouter ${N} avant de s'arrêter, (3) augmenter counter à chaque tour. ${good.includes("true")?"Ici on ajoute d'abord, puis on teste : le break vient après l'ajout de "+N+".":"La condition ≤ "+N+" laisse passer le tour où counter = "+N+"."}`,
    `sum = 0\ncounter = ${N}\nfor i = 1 to counter\n    sum = sum + i\nend\nprint (sum)`),bad);
});

G.PR.push(function(){ // recherche dans une liste chaînée ou un tableau non trié
  const N=pk([8,16,50,100,1000,1024]),st=pk(["a singly linked list","an unsorted array"]),lg=Math.floor(Math.log2(N))+1,reasons={};
  reasons[num(lg)]=`C'est la recherche dichotomique. Elle exige un tableau trié avec accès direct au milieu, ce que n'a pas ${st==="a singly linked list"?"une liste chaînée":"un tableau non trié"}.`;
  reasons[num(N/2)]=`C'est environ le nombre moyen de comparaisons, pas le pire cas.`;
  reasons[num(N-1)]=`Dans le pire cas (élément en dernière position ou absent), on compare les ${N} éléments, pas ${N-1}.`;
  reasons["1"]=`C'est le meilleur cas (élément en tête), pas le pire.`;
  return withWhy(mk("PR",`In the worst case, how many comparisons are needed to search ${st} of length ${N} for a given element?`,num(N),[num(lg),num(N/2),num(N-1),"1"],
    `On ne peut que parcourir les éléments un par un depuis le début. Dans le pire cas, l'élément est le dernier ou absent : ${N} comparaisons, soit O(n).`),reasons);
});

// Leçon du site Apprendre correspondant à chaque générateur (même ordre que les G.xx.push ci-dessus)
const GN={
  LA:["LA2","LA2","LA5","LA1","LA3","LA6","LA4","LA2","LA6","LA3","LA1","LA5"],
  PS:["PS1","PS5","PS3","PS5","PS5","PS5","PS2","PS1","PS6","PS6","PS6","PS4","PS6","PS2"],
  AN:["AN1","AN1","AN2","AN3","AN3","AN4","AN4","AN5","AN4","AN4","AN5"],
  ML:["ML3","ML5","ML5","ML4","ML1","ML1","ML5","ML4"],
  PR:["PR4","PR4","PR1","PR4","PR5","PR4","PR5","PR5","PR4","PR4","PR5"]
};

// Construit k questions générées pour un sujet, de façon déterministe à partir de la graine
// Formats des exemples officiels (ajoutés en dernier) : au moins un par simulation dans ces matières
const OFFICIAL={AN:[10],PS:[13],PR:[8,9,10]};
function genTopic(t,k,seed){
  R=RNG(seed);const order=shufR(G[t].map((_,i)=>i)),out=[];
  if(OFFICIAL[t]&&k>0){const f=pk(OFFICIAL[t]);order.splice(order.indexOf(f),1);order.unshift(f)}
  for(let i=0;i<k;i++){const gi=order[i%order.length],q=G[t][gi]();q.n=GN[t][gi];out.push(q)}
  R=Math.random;return out;
}
