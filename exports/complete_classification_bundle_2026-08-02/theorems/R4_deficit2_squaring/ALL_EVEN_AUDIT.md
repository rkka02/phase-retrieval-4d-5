# all-even resonance proof 핵심 감사

작성일: 2026-08-02  
대상: `d=2n`에서 half-turn resonance `cos(phi)->0`를 이용한 `m_C(d)<=4d-5` 논증.

## 감사 결론

현재 전달된 증명의 핵심 네 단계에는 algebraic gap을 찾지 못했다.

1. `c=0`에서 normalized q-Wronski의 odd coefficient block이 사라지고, base locus는
   
   \[
   U=Fh(t^2),\qquad V=Fk(t^2)
   \]
   
   로 분해된다.
2. primitive factorization `F=P(t^2)+tQ(t^2)`, `gcd(P,Q)=1`에서 first odd jet은
   
   \[
   \mathcal J_0(P)
   =-2t\,N_F(t^2)\operatorname{Wr}(h,k)(-t^2),
   \]
   
   \[
   N_F(u)=P(-u)^2+uQ(-u)^2.
   \]
3. target의 paired positive roots 때문에 `N_F|H`이고 `N_F(u)>0` for `u>0`; 따라서 `N_F`는 상수이며 `F`도 상수다.
4. `d=2n`이면 `deg h,deg k<=n-1`, 따라서
   
   \[
   \deg\operatorname{Wr}(h,k)\le2n-4=d-4,
   \]
   
   그러나 target `H`의 차수는 `d-3`; 모순이다.

`audit_squaring_lift.py`는 first-jet identity를 독립 symbolic expansion으로 검산했고 모든 test를 통과했다.

## 문서화 시 반드시 명시할 두 점

- `F=P(t^2)+tQ(t^2)`는 `P,Q`가 서로소가 되도록 primitive하게 잡아야 한다. 그래야 `N_F(u)>0` on `u>0`가 즉시 성립한다.
- projective fiber sequence에서 scalar `lambda_n/c_n`가 nonzero finite limit을 갖는 이유는 `J_0(P_0) != 0`와 target odd block의 비영성이다. 이 한 문장을 생략하면 독자가 compactness step에서 멈출 수 있다.

이 두 문장을 보강하면 all-even proof는 squaring-lift corollary의 base theorem으로 사용할 수 있다.
