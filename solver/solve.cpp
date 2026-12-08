// Full equilibrium solver for the red/black 1-10 card game.
// Assumptions: equal cards = tie (no point, first decider unchanged);
// F (first decider) may guess; if F guesses the round is decided by the guess;
// otherwise S may guess; otherwise cards compared. Guess right: +2 to guesser,
// wrong: +1 to opponent. Cards played are always consumed. Round winner decides
// first next round. If all 10 rounds pass with nobody at 4 -> 0.5.
#include <bits/stdc++.h>
using namespace std;

static double* memo;            // index: setF(10) setS(10) sf(2) ss(2)
static inline int key(int a,int b,int sf,int ss){return (((a<<10)|b)<<4)|(sf<<2)|ss;}
long long nsolved=0;

// Solve matrix game: row player maximizes. A is m x n (row-major). Returns value,
// fills x (row strategy) and y (col strategy) if non-null.
double solveGame(const vector<double>& A,int m,int n,vector<double>* xs,vector<double>* ys){
    // quick saddle check
    double mn=1e9,mx=-1e9; for(double v:A){mn=min(mn,v);mx=max(mx,v);}
    if(mx-mn<1e-12){ if(xs){xs->assign(m,0);(*xs)[0]=1;} if(ys){ys->assign(n,0);(*ys)[0]=1;} return mn; }
    double shift=1.0-mn;
    int R=m, C=n+m; // tableau rows m, columns n+m (+rhs)
    vector<double> T((R+1)*(C+1),0.0);
    auto at=[&](int r,int c)->double&{return T[r*(C+1)+c];};
    for(int i=0;i<m;i++){ for(int j=0;j<n;j++) at(i,j)=A[i*n+j]+shift; at(i,n+i)=1; at(i,C)=1; }
    for(int j=0;j<n;j++) at(R,j)=-1; // objective row: maximize sum y
    vector<int> basis(m); for(int i=0;i<m;i++) basis[i]=n+i;
    const double eps=1e-7;
    for(int it=0;it<100000;it++){
        int pc=-1;
        for(int j=0;j<C;j++) if(at(R,j)<-eps){pc=j;break;} // Bland
        if(pc<0)break;
        int pr=-1; double best=1e300;
        for(int i=0;i<R;i++) if(at(i,pc)>eps){
            if(at(i,C)<0) at(i,C)=0;
            double r=at(i,C)/at(i,pc);
            if(pr<0 || r<best-1e-12 || (fabs(r-best)<=1e-12 && basis[i]<basis[pr])){best=r;pr=i;}
        }
        if(pr<0){fprintf(stderr,"unbounded m=%d n=%d it=%d pc=%d\n",m,n,it,pc);for(int i=0;i<m;i++){for(int j=0;j<n;j++)fprintf(stderr,"%.17g ",A[i*n+j]);fprintf(stderr,"\n");}exit(1);}
        double p=at(pr,pc);
        for(int j=0;j<=C;j++) at(pr,j)/=p;
        for(int i=0;i<=R;i++) if(i!=pr){ double f=at(i,pc); if(f!=0) for(int j=0;j<=C;j++) at(i,j)-=f*at(pr,j);}
        basis[pr]=pc;
    }
    double s=at(R,C);
    if(ys){ ys->assign(n,0); for(int i=0;i<R;i++) if(basis[i]<n) (*ys)[basis[i]]=at(i,C)/s; }
    if(xs){ xs->assign(m,0); for(int i=0;i<m;i++) (*xs)[i]=at(R,n+i)/s; }
    return 1.0/s-shift;
}

int cmpRound(int a,int b){ // +1 if F card a wins, -1 if S wins, 0 tie
    if(a==b) return 0;
    int hi=max(a,b),lo=min(a,b);
    int w = (hi-lo>=3)?hi:lo;
    return w==a?1:-1;
}

double V(int sF,int sS,int f,int s);
// child value from F's perspective given outcome
inline double child(int sF,int sS,int f,int s,int nextFirstIsF){
    if(f>=4) return 1.0; if(s>=4) return 0.0;
    if(nextFirstIsF) return V(sF,sS,f,s);
    return 1.0-V(sS,sF,s,f);
}

struct Act{int card; int guess;}; // guess=0 pass, else value guessed

void buildActions(int set,int oppSet,vector<Act>& out){
    out.clear();
    for(int c=1;c<=10;c++) if(set>>(c-1)&1){
        out.push_back({c,0});
        for(int y=1;y<=10;y++) if(oppSet>>(y-1)&1) out.push_back({c,y});
    }
}

void buildMatrix(int sF,int sS,int f,int s,vector<Act>& ra,vector<Act>& ca,vector<double>& A){
    buildActions(sF,sS,ra); buildActions(sS,sF,ca);
    int m=ra.size(), n=ca.size();
    A.assign(m*n,0);
    for(int i=0;i<m;i++)for(int j=0;j<n;j++){
        int cf=ra[i].card, cs=ca[j].card;
        int nF=sF&~(1<<(cf-1)), nS=sS&~(1<<(cs-1));
        double v;
        if(ra[i].guess){
            if(ra[i].guess==cs) v=child(nF,nS,f+2,s,1);
            else v=child(nF,nS,f,s+1,0);
        } else if(ca[j].guess){
            if(ca[j].guess==cf) v=child(nF,nS,f,s+2,0);
            else v=child(nF,nS,f+1,s,1);
        } else {
            int r=cmpRound(cf,cs);
            if(r>0) v=child(nF,nS,f+1,s,1);
            else if(r<0) v=child(nF,nS,f,s+1,0);
            else { if(nF==0) v=0.5; else v=V(nF,nS,f,s); }
        }
        A[i*n+j]=v;
    }
}

double V(int sF,int sS,int f,int s){
    if(sF==0) return 0.5;
    int k=key(sF,sS,f,s);
    if(memo[k]>=0) return memo[k];
    vector<Act> ra,ca; vector<double> A;
    buildMatrix(sF,sS,f,s,ra,ca,A);
    double v=solveGame(A,ra.size(),ca.size(),nullptr,nullptr);
    memo[k]=v; nsolved++;
    if(nsolved%200000==0){fprintf(stderr,"solved %lld\n",nsolved);}
    return v;
}


struct Next{int key; bool term; double tv;};
// returns child state (canonical) for outcome; term if game over (tv = value for F)
int main(int argc,char**argv){
    size_t N=1u<<24; memo=new double[N]; for(size_t i=0;i<N;i++) memo[i]=-1;
    int FULL=(1<<10)-1;
    double v0=V(FULL,FULL,0,0);
    printf("states solved %lld\n",nsolved);
    printf("ROOT P(first decider wins)=%.5f\n",v0);
    // forward pass
    map<int,double> cur; cur[key(FULL,FULL,0,0)]=1.0;
    double endRound[12]={0};
    // stats
    double rF[11]={0},rFg[11]={0},rSg[11]={0},rReach[11]={0},rFgc[11]={0},rSgc[11]={0};
    double cardPass[11]={0}, cardGuess[11]={0}; double holdC[11]={0},holdG[11]={0}; double tgtRank[11]={0}; double tgtVal[11]={0};
    map<tuple<int,int,int>,pair<double,double>> gByNS; // (n, myscore, oppscore) -> (reach*guessprob, reach) for any decider
    for(int round=0;round<10 && !cur.empty();round++){
        map<int,double> nxt;
        for(auto& [k,p]:cur){
            int ss=k&3, sf=(k>>2)&3, sS=(k>>4)&1023, sF=(k>>14)&1023;
            vector<Act> ra,ca; vector<double> A,x,y;
            buildMatrix(sF,sS,sf,ss,ra,ca,A);
            int m=ra.size(), n=ca.size();
            solveGame(A,m,n,&x,&y);
            if(round==0){
                printf("Round1 first-decider strategy:\n"); for(int i=0;i<m;i++) if(x[i]>1e-6) printf("  card %d %s%d : %.4f\n",ra[i].card,ra[i].guess?"guess ":"pass",ra[i].guess,x[i]);
                printf("Round1 second-decider strategy:\n"); for(int j=0;j<n;j++) if(y[j]>1e-6) printf("  card %d %s%d : %.4f\n",ca[j].card,ca[j].guess?"guess ":"pass",ca[j].guess,y[j]);
            }
            double pFg=0,pSg=0,pFgc=0,pSgc=0, pFpass=0;
            vector<double> margF(11,0),margS(11,0);
            for(int i=0;i<m;i++){ margF[ra[i].card]+=x[i]; holdC[ra[i].card]+=p*x[i]; if(ra[i].guess){ pFg+=x[i]; holdG[ra[i].card]+=p*x[i]; int rk=0; for(int v=ra[i].guess+1;v<=10;v++) if(sS>>(v-1)&1) rk++; tgtRank[rk]+=p*x[i]; tgtVal[ra[i].guess]+=p*x[i];} else pFpass+=x[i]; }
            for(int j=0;j<n;j++){ margS[ca[j].card]+=y[j]; if(ca[j].guess) pSg+=y[j]; }
            // F perspective n=opp cards left
            int nn=__builtin_popcount(sS);
            auto& e1=gByNS[{nn,sf,ss}]; e1.first+=p*pFg; e1.second+=p;
            auto& e2=gByNS[{nn,ss,sf}]; e2.first+=p*pFpass*pSg; e2.second+=p*pFpass;
            rReach[round]+=p; rFg[round]+=p*pFg; rSg[round]+=p*pFpass*pSg;
            for(int i=0;i<m;i++)for(int j=0;j<n;j++){
                double q=p*x[i]*y[j]; if(q<1e-12) continue;
                int cf=ra[i].card, cs=ca[j].card;
                int nF=sF&~(1<<(cf-1)), nS=sS&~(1<<(cs-1));
                int f=sf,s2=ss,firstF=1;
                if(ra[i].guess){ cardGuess[cf]+=q; if(ra[i].guess==cs){f+=2;rFgc[round]+=q;} else {s2+=1;firstF=0;} }
                else if(ca[j].guess){ cardGuess[cs]+=q; cardPass[cf]+=q; if(ca[j].guess==cf){s2+=2;firstF=0;rSgc[round]+=q;} else {f+=1;} }
                else { cardPass[cf]+=q; cardPass[cs]+=q; int r=cmpRound(cf,cs); if(r>0)f++; else if(r<0){s2++;firstF=0;} }
                if(f>=4||s2>=4||nF==0){ endRound[round+1]+=q; continue; }
                int nk = firstF? key(nF,nS,f,s2) : key(nS,nF,s2,f);
                nxt[nk]+=q;
            }
        }
        cur.swap(nxt);
    }
    printf("\nround reach  P(F guesses)  P(S guesses)  F-guess-correct  S-guess-correct  (all as share of all games)\n");
    for(int r=0;r<10;r++) printf("%2d  %.4f  %.4f  %.4f  %.4f  %.4f\n",r+1,rReach[r],rFg[r],rSg[r],rFgc[r],rSgc[r]);
    printf("\ngame ends after round: "); double el=0; for(int r=1;r<=10;r++){printf("%d:%.4f ",r,endRound[r]); el+=r*endRound[r];} printf("\nexpected rounds %.3f\n",el);
    double tp=0,tg=0; for(int c=1;c<=10;c++){tp+=cardPass[c];tg+=cardGuess[c];}
    printf("\ncard usage in compared/played rounds (share): "); for(int c=1;c<=10;c++) printf("%d:%.3f ",c,cardPass[c]/tp);
    printf("\ncard burned when guessing (share): "); for(int c=1;c<=10;c++) printf("%d:%.3f ",c,cardGuess[c]/tg);
    printf("\n\nguess prob by (opp cards left n, my score, opp score) [decider's own perspective], reach>0.002:\n");
    for(auto& [k,v]:gByNS) if(v.second>0.002) printf("n=%d %d-%d  reach=%.4f  Pguess=%.3f\n",get<0>(k),get<1>(k),get<2>(k),v.second,v.first/v.second);
    printf("\nP(first decider guesses | card they put down): "); for(int c=1;c<=10;c++) printf("%d:%.3f ",c,holdC[c]>0?holdG[c]/holdC[c]:0);
    double tr=0; for(int r=0;r<11;r++) tr+=tgtRank[r];
    printf("\nguess target = opponent's k-th highest remaining card (k from 1): "); for(int r=0;r<10;r++) printf("%d:%.3f ",r+1,tgtRank[r]/tr);
    printf("\nguess target value: "); for(int v=1;v<=10;v++) printf("%d:%.3f ",v,tgtVal[v]/tr);
    printf("\n");
    // export all states with >=7 cards each, all scores 0..3
    {
      vector<vector<int>> byPop(11); for(int m=0;m<1024;m++) byPop[__builtin_popcount(m)].push_back(m);
      FILE* fe=fopen("export.bin","wb"); long cnt=0;
      for(int n=10;n>=7;n--) for(int a:byPop[n]) for(int b:byPop[n]) for(int f=0;f<4;f++) for(int t=0;t<4;t++){ double v=V(a,b,f,t); fwrite(&v,8,1,fe); cnt++; }
      fclose(fe); printf("exported %ld\n",cnt);
    }
    FILE* fp=fopen("memo.bin","wb"); fwrite(memo,sizeof(double),N,fp); fclose(fp);
    return 0;
}
