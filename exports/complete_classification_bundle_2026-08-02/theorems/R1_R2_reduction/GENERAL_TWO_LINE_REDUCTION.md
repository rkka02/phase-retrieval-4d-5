# 일반 차원의 two-line 환원 정리

작성일: 2026-08-02  
표기: 프로젝트 `CONVENTION.md` §15를 따른다.

이 문서는 기존 `theorem_d6_m19/PROOF.md`에서 차원별로 쓰였던 환원을 일반
차원에서 완결한다. 핵심 결론은 다음 두 문장이다.

1. two-line 프레임의 phase retrievability는 표준 시스템의 실해 부재와 **동치**다.
2. 표준 시스템은 공명만 피하면 자동으로 0차원이며, 모든 복소해의 scheme 길이는
   항상 `Catalan C_{d-2}`다. 따라서 CAS가 따로 0차원성이나 복소 차수를 증명할
   필요가 없다. 남는 계산 과제는 오직 실점의 유무다.

---

## 1. 설정과 정확한 비공명 조건

`d>=2`라 하고

\[
a(z)=(1,\bar z,\ldots,\bar z^{d-1})^\top,
\qquad
f_x(z)=\sum_{j=1}^d x_jz^{j-1}.
\]

서로 다른 실수 `r_1,...,r_{2d-1}`와 서로 다른 비영 실수
`s_1,...,s_{2d-4}`를 택한다. `|zeta|=1`이고

\[
q:=\zeta^2
\]

라 하자. 이 문서에서 필요한 정확한 조건은

\[
\tag{NR_d}
q^k\ne1\qquad(1\le k\le d-1)
\]

이다. 프로젝트의 기존 조건인 “`zeta^2`가 무한 위수”는 `(NR_d)`의 충분조건이지만
필요조건은 아니다. 유한 위수여도 `ord(zeta^2)>d-1`이면 모든 결론이 그대로
성립한다.

측정 프레임은

\[
A=\bigl[a(r_1)\ \cdots\ a(r_{2d-1})\
 a(\zeta s_1)\ \cdots\ a(\zeta s_{2d-4})\bigr]
\in\mathbb C^{d\times(4d-5)}.
\]

또

\[
g(t)=\prod_{\ell=1}^{2d-4}(t-s_\ell)
=\sum_{j=0}^{2d-4}g_jt^j,
\qquad g_0\ne0.
\]

---

## 2. 실선 샘플이 만드는 zero-flip 분해

### 보조정리 2.1 — zero-flip 정규형

`Phi_A(x)=Phi_A(y)`라 하자. `F=f_x`, `G=f_y`라 쓰면 실선의 `2d-1`개
측정으로부터

\[
F F^\#=G G^\#
\]

가 다항식 항등식으로 성립한다.

**증명.** 좌변의 차는 차수 `<=2d-2`인 다항식이고 서로 다른 실근을 `2d-1`개
갖는다. 따라서 영다항식이다. ∎

`F,G`가 모두 영이 아닌 경우 `h=gcd(F,G)`를 잡고

\[
F=hu,\qquad G=hv,\qquad \gcd(u,v)=1
\]

로 쓰자. 그러면

\[
uu^\#=vv^\#.
\]

`u|vv^#`이고 `gcd(u,v)=1`이므로 `u|v^#`이다. 양변의 차수도 같으므로 어떤
`c in C^times`에 대해 `v^#=cu`이고, 원래 항등식에 대입하면 `|c|=1`이다.
따라서

\[
\tag{2.1}
F=hu,\qquad G=\omega h u^\#,
\qquad |\omega|=1.
\]

이것이 일반 zero-flip 정규형이다.

---

## 3. partial flip을 없애는 차수 논증

`n=deg F`, `k=deg u`라 하자. 실수 `t`에 대해

\[
D_\zeta(t):=|F(\zeta t)|^2-|G(\zeta t)|^2
=|h(\zeta t)|^2 H_{u,\zeta}(t),
\]

\[
H_{u,\zeta}(t)
:=|u(\zeta t)|^2-|u^\#(\zeta t)|^2.
\]

`H_{u,zeta}`가 영다항식이 아니라고 하자.

- 상수항은 두 항에서 같으므로 소거된다. 따라서 `t|H_{u,zeta}`.
- 최고차항도 두 항에서 같으므로 소거된다. 따라서
  `deg H_{u,zeta}<=2k-1`.
- 그러므로 비영 실근은 많아야 `2k-2`개다.
- `|h(zeta t)|^2=0`인 실수 `t`는 정확히 `h(zeta t)=0`인 `t`이므로 많아야
  `deg h=n-k`개다.

따라서 영이 아닌 `D_zeta`의 서로 다른 비영 실근 수는

\[
\tag{3.1}
\le(n-k)+(2k-2)=n+k-2\le2d-4.
\]

그런데 `D_zeta(s_l)=0`인 점이 정확히 `2d-4`개다. 따라서 모든 부등식이
등호여야 하고

\[
n=k=d-1,\qquad \deg h=0.
\]

즉 영이 아닌 경우 비자명한 모호성은 완전한 계수 켤레뿐이다.

같은 내용을 프로젝트 보고에서 쓰던 형태로 적으면 더 날카롭다. `k<=d-2`이면
`h`가 흡수할 수 있는 회전선점은 많아야 `d-1-k`개이므로 `H_{u,zeta}`에는 적어도

\[
(2d-4)-(d-1-k)=d+k-3
\]

개의 비영 실근이 남는다. 그러나

\[
d+k-3>2k-2
\iff k\le d-2.
\]

따라서 이 경우 `H_{u,zeta}`는 반드시 영다항식이어야 한다.

---

## 4. 곱셈 불변 유리함수 보조정리

### 보조정리 4.1

`R in C(z)`가 비상수이고

\[
R(qz)=R(z)
\]

를 만족한다고 하자. 그러면 `q`는 유한 위수이고

\[
\operatorname{ord}(q)\le\deg R.
\]

여기서 `deg R`은 기약표현의 분자·분모 차수의 최댓값이다.

**증명.** `R`에 `C^times` 안의 영점이나 극점이 있으면 그 점의 `q`-궤도 전체가
같은 종류의 영점 또는 극점이다. 무한 궤도는 불가능하고, 궤도 길이는
`deg R` 이하이므로 `q`의 위수도 `deg R` 이하이다. 그런 영점·극점이 전혀
없으면 `R(z)=cz^m`이고, 불변성은 `q^m=1`을 준다. 다시 `ord(q)<=|m|<=deg R`이다. ∎

이제 `H_{u,zeta}=0`이면

\[
\frac{u(\zeta t)}{u^\#(\zeta t)}
=
\frac{u(\zeta^{-1}t)}{u^\#(\zeta^{-1}t)}.
\]

`R=u/u^#`라 하고 `z=\zeta^{-1}t`로 두면

\[
R(qz)=R(z).
\]

그런데 `deg R<=k<=d-1`이고 `(NR_d)`가 성립하므로 보조정리 4.1에 의해 `R`은
상수다. 즉 `u^#`는 `u`의 단위원 스칼라배이고 (2.1)의 모호성은 전역위상뿐이다.

따라서 다음이 증명되었다.

### 정리 4.2 — 일반 차원의 강제 정리

`(NR_d)` 아래에서 two-line 프레임의 모든 비자명한 모호성은, 전역위상을 제외하면,

\[
f_y=f_x^#
\]

형태다. partial zero flip은 존재하지 않는다.

---

## 5. multiplicative Wronski 사상

`V_d=C[t]_{<=d-1}`라 하자. `U,V in V_d`에 대해

\[
\mathcal W_\zeta(U,V)(t)
:=\frac{i}{2}\Bigl(
U(\zeta t)V(\zeta^{-1}t)
-U(\zeta^{-1}t)V(\zeta t)
\Bigr).
\]

이는 교대쌍선형이므로 선형사상

\[
\mathcal W_\zeta:\Lambda^2V_d
\longrightarrow t\,\mathbb C[t]_{\le2d-3}
\]

을 정의한다. `U=(u_1,...,u_d)^T`, `V=(v_1,...,v_d)^T`이고
`p_{pq}=u_pv_q-u_qv_p`라 하면 직접 전개로

\[
\tag{5.1}
\mathcal W_\zeta(U,V)(t)
=\sum_{n=1}^{2d-3}d_nt^n,
\]

\[
\tag{5.2}
d_n=
\sum_{\substack{p<q\\p+q=n+2}}
\sin((q-p)\varphi)p_{pq},
\qquad \zeta=e^{i\varphi}.
\]

이는 프로젝트 표준식과 정확히 같다.

### 정리 5.1 — decomposable base point의 정확한 분류

다음이 동치다.

1. `W_zeta`의 kernel에 비영 decomposable bivector가 없다.
2. `W_zeta`가 `Gr(2,d)` 위에서 base-point-free다.
3. `zeta^{2k}!=1` for all `1<=k<=d-1`, 즉 `(NR_d)`가 성립한다.

**증명.** `W_zeta(U,V)=0`이고 `U,V`가 독립이면

\[
\frac{U(qz)}{V(qz)}=\frac{U(z)}{V(z)}.
\]

보조정리 4.1과 `deg(U/V)<=d-1`을 쓰면 `(NR_d)` 아래에서는 불가능하다.
반대로 `q^N=1`인 `N<=d-1`이 있으면 `U=1`, `V=t^N`이 독립이고
`W_zeta(U,V)=0`이다. ∎

이 정리는 기존 증명의 “associated multiplicative Wronskian has no nonzero
 decomposable base point” 문장을 일반 차원에서 완전히 정당화한다.

---

## 6. 유한·평탄성과 Catalan 중복도

`(NR_d)` 아래에서 (5.1)은 사상

\[
\tag{6.1}
W_\zeta:\operatorname{Gr}(2,d)
\longrightarrow
\mathbb P\bigl(t\mathbb C[t]_{\le2d-3}\bigr)
\simeq\mathbb P^{2d-4}
\]

을 정의한다. 각 `d_n`은 서로 다른 anti-diagonal의 Plücker 좌표만 사용하고,
`sin(k phi)!=0` for `1<=k<=d-1`이므로 이 좌표 선형형식들은 서로 독립이다.

### 정리 6.1

`W_zeta`는 유한·전사·평탄 사상이고 그 차수는

\[
\deg W_\zeta
=
\deg\operatorname{Gr}(2,d)
=
C_{d-2}
=
\frac1{d-1}\binom{2d-4}{d-2}.
\]

특히 **모든** scheme-theoretic fiber의 길이가 중복도를 포함해 `C_{d-2}`다.

**증명.** 이 사상은 Plücker 선다발 `O_Gr(1)`의 base-point-free 선형부분계로
정의되므로

\[
W_\zeta^*O_{\mathbb P^{2d-4}}(1)=O_{\operatorname{Gr}}(1).
\]

양의 차원 fiber가 있으면 그 안에 사영곡선 `C`가 존재한다. 사상이 `C`에서
상수이므로 당김 선다발의 `C` 위 차수는 0이지만, Plücker `O(1)`은 ample이라
차수가 양수다. 모순이므로 사상은 quasi-finite이고, 사영사상이므로 finite다.
양쪽 차원이 `2d-4`이므로 상은 전체 target이다.

Hyperplane class를 `H`라 하면 projection formula로

\[
\deg(W_\zeta)
=\int_{\operatorname{Gr}(2,d)}c_1(O(1))^{2d-4}
=\deg\operatorname{Gr}(2,d)=C_{d-2}.
\]

마지막으로 source Grassmannian은 smooth, 따라서 Cohen--Macaulay이고 target은
regular이다. 같은 차원의 finite morphism에 miracle flatness를 적용하면
`W_zeta`는 finite flat이다. 따라서 모든 fiber의 scheme 길이가 그 rank,
즉 `C_{d-2}`다. ∎

**계산상 중요한 귀결.** 유효한 `zeta`에서 표준 시스템이 양차원일 가능성은 없다.
CAS가 `dim>0`을 보고하면 공명, 입력 생성, 변수 순서, 또는 solver 해석 중 하나가
잘못된 것이다.

---

## 7. 표준 시스템과 phase retrieval의 정확한 동치

`x=u+iv`, `u,v in R^d`라 하자. `x`와 `bar x`의 회전선 intensity 차이는

\[
|f_x(\zeta t)|^2-|f_{\bar x}(\zeta t)|^2
=-4\mathcal W_\zeta(u,v)(t).
\]

`u,v`가 독립일 때 `p=u wedge v`는 `Gr(2,d)(R)`의 점이다. 회전선점에서 차이가
0이면 (5.1)의 다항식은 `t,s_1,...,s_{2d-4}`에서 영이므로

\[
\mathcal W_\zeta(p)(t)=c\,t g(t).
\]

정리 5.1 때문에 `c=0`일 수 없다. `t`의 계수를 비교하면

\[
\sin\varphi\,p_{12}=c g_0\ne0.
\]

따라서 fiber 전체가 단일 차트 `p_{12}!=0`에 놓인다. `p_{12}=1`로 정규화하고

\[
u=(1,0,\alpha_3,\ldots,\alpha_d)^\top,
\qquad
v=(0,1,\beta_3,\ldots,\beta_d)^\top
\]

로 쓰면 `d_1=sin phi`, `c=sin phi/g_0`이고 정확히

\[
\tag{7.1}
E_n:\quad g_0d_n-g_{n-1}\sin\varphi=0,
\qquad n=2,\ldots,2d-3
\]

을 얻는다.

역으로 (7.1)의 실해는 `p_{12}=1`인 실 2-plane을 주고,
`x=u+iv`와 `bar x`는 전역위상으로 같지 않으면서 모든 실선·회전선 측정이 같다.

따라서 다음이 성립한다.

### 주정리 7.1 — 일반 two-line 환원 정리

`(NR_d)` 아래에서 다음은 동치다.

1. 표시한 `4d-5`개 측정벡터로 이루어진 프레임 `A`가 phase retrievable이다.
2. `Gr(2,d)(R)`의 fiber `W_zeta^{-1}([tg])`가 비어 있다.
3. 표준 시스템 (7.1)이 실해를 갖지 않는다.

또한 표준 시스템은 항상 0차원이고 복소 scheme 길이는 중복도 포함
`C_{d-2}`다.

이는 단순한 충분조건이 아니라 정확한 필요충분조건이다.

---

## 8. `d=8, m=27`에의 적용

다음을 택한다.

\[
\zeta=\frac{-13+84i}{85},
\qquad
R=\{-7,-6,\ldots,7\},
\]

\[
S=(-7,-6,-5,-4,-3,-2,-1,1,3,4,6,7).
\]

`2 Re(zeta)=-26/85`는 정수가 될 수 없으므로 `zeta`는 root of unity가 아니고,
따라서 `(NR_8)`이 성립한다. 주정리 7.1에 의해 이 프레임의 phase retrievability는
12변수 표준 시스템의 실해 부재와 정확히 동치이며, 복소 scheme 길이는 자동으로

\[
C_6=132
\]

이다.

사용자가 보고한 exact msolve RUR/실근 격리 결과는 `n_R=0`이다. 따라서 그
certificate와 본 일반 환원 정리를 결합하면

\[
\boxed{\mathrm{PR}(8)\text{ is true, hence }m_{\mathbb C}(8)\le27.}
\]

현재 작업환경에서는 `msolve` 실행파일과 해당 `.msout`/RUR 파일이 없어 실근 0을
독립 재실행하지는 못했다. 다만 다음은 독립적으로 재구성·검산했다.

- q-Wronskian 직접 전개와 Plücker 공식이라는 서로 다른 두 경로가 같은 12개
  정수계수 방정식을 준다.
- 사용자에게서 제시된 Gaussian-integer 프레임을 독립 재구성했다.
- `27 x 64` exact `hcoord` 측정행렬의 rank가 27이고, 명시적 `27 x 27` minor가
  비영임을 정수 산술로 확인했다.

재현 코드는 `verify_d8_flagship_standalone.py`에 있다.

---

## 9. 증명 의존성 체크리스트

본 환원은 다음 외부의 미증명 가정을 사용하지 않는다.

- 다항식의 근 개수와 gcd/unique factorization.
- 보조정리 4.1의 유리함수 궤도 논증.
- ample 선다발은 모든 사영곡선에서 양의 차수를 갖는다는 표준 사실.
- finite morphism에 대한 projection formula와 smooth-to-regular miracle flatness.
- Plücker embedding에서 `deg Gr(2,d)=C_{d-2}`라는 고전적 Schubert 계산.

phase retrieval 특유의 숨은 genericity 가정은 없다. `r_l`, `s_l`의 distinctness,
`s_l!=0`, 그리고 `(NR_d)`만 필요하다.
