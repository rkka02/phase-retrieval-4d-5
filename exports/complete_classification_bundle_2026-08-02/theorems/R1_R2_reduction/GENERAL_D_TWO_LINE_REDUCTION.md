# 일반 차원 two-line 환원 정리

**기준일:** 2026-08-02  
**표기:** 프로젝트 `CONVENTION.md` v2.0  
**지위:** 아래의 환원 정리와 증명은 차원 일반의 수학적 논증이다. 마지막의 \(d=8\) 결론은 사용자가 보고한 msolve exact 결과(0차원·실해 0)를 입력 사실로 사용할 때의 조건부 귀결이며, 이 샌드박스에서는 msolve가 없어 그 실근 격리 출력 자체를 재실행하지 못했다. 표준 입력과 \(\operatorname{rank}_{\mathbb R}\mathcal L_A=27\)은 독립 재구축했다.

---

## 1. 정리

\(d\ge 3\)라 하자. 프로젝트 convention에 따라

\[
a(z):=(1,\bar z,\ldots,\bar z^{d-1})^\top,
\qquad
f_x(z):=a(z)^\dagger x=\sum_{r=0}^{d-1}x_{r+1}z^r,
\]

\[
f^\#(z):=\overline{f(\bar z)}
\]

로 둔다. 서로 다른 실수

\[
r_1,\ldots,r_{2d-1}\in\mathbb R
\]

와 서로 다른 0이 아닌 실수

\[
s_1,\ldots,s_{2d-4}\in\mathbb R^\times
\]

를 택한다. 또한

\[
\zeta=e^{\mathrm i\phi},\qquad |\zeta|=1,
\]

이고 다음의 유한한 wall-free 조건을 가정한다.

\[
\sin(k\phi)\ne0,\qquad k=1,\ldots,d-1.
\tag{1.1}
\]

이는 \(\zeta^2\)의 위수가 무한이거나 \(d-1\)보다 크다는 것과 동치이다. 프로젝트의 기존 가정 “\(\zeta^2\) 무한 위수”는 (1.1)을 자동으로 함의하므로 그대로 충분하지만, 실제 논증에는 더 약한 (1.1)만 필요하다. 측정 프레임은

\[
A=
\bigl[
 a(r_1)\ \cdots\ a(r_{2d-1})\ 
 a(\zeta s_1)\ \cdots\ a(\zeta s_{2d-4})
\bigr]
\in\mathbb C^{d\times(4d-5)}.
\]

다항식

\[
g(t):=\prod_{\ell=1}^{2d-4}(t-s_\ell)
      =\sum_{j=0}^{2d-4}g_jt^j
\]

를 정의한다. \(g_0\ne0\)이다.

\(p_{pq}\)를 \(\operatorname{Gr}(2,d)\)의 Plücker 좌표라 하고

\[
d_n(p):=
\sum_{\substack{1\le p<q\le d\\p+q=n+2}}
\sin((q-p)\phi)\,p_{pq},
\qquad n=1,\ldots,2d-3
\]

로 둔다. \(p_{12}=1\) 차트에서

\[
u=(1,0,\alpha_3,\ldots,\alpha_d)^\top,
\qquad
v=(0,1,\beta_3,\ldots,\beta_d)^\top
\]

로 쓰고 \(p_{pq}=u_pv_q-u_qv_p\)를 대입한다. 표준 시스템은

\[
\boxed{
E_n:\quad g_0d_n-g_{n-1}\sin\phi=0,
\qquad n=2,\ldots,2d-3.
}
\]

이는 \(2d-4\)변수의 \(2d-4\)개 실계수 다항식계이다.

### Theorem A — certificate transfer

위 가정에서 다음은 동치이다.

1. \(A\)가 phase retrievable하지 않다.
2. 표준 시스템 \((E_2,\ldots,E_{2d-3})\)이 실해를 갖는다.

따라서 표준 시스템이 0차원이고 exact 실근 격리로 실해가 0개임을 인증하면, 그 사실만으로 \(A\)는 모든 신호에 대해 phase retrievable이다.

또한 표준 시스템의 복소 스킴 길이는 중복도를 포함하여

\[
\deg \operatorname{Gr}(2,d)
=
C_{d-2}
=
\frac1{d-1}\binom{2d-4}{d-2}
\]

이다.

---

## 2. 첫 번째 직선: 모든 모호성은 zero flip이다

\(\Phi_A(x)=\Phi_A(y)\)라 하자. \(f=f_x\), \(g=f_y\)로 쓴다. 실수 \(r\)에서는

\[
|f(r)|^2=f(r)f^\#(r).
\]

따라서

\[
F(z):=f(z)f^\#(z)-g(z)g^\#(z)
\]

는 차수가 최대 \(2d-2\)인 다항식이고, 서로 다른 \(2d-1\)개의 \(r_j\)에서 0이다. 그러므로

\[
ff^\#=gg^\#.
\tag{2.1}
\]

\(f=0\)이면 (2.1)에서 \(g=0\)이므로 모호성은 자명하다. 이제 \(f,g\ne0\)라 하자. \(h=\gcd(f,g)\)를 monic으로 잡고

\[
f=hu,\qquad g=hv,\qquad \gcd(u,v)=1
\]

로 쓴다. (2.1)을 약분하면

\[
uu^\#=vv^\#.
\tag{2.2}
\]

\(u\mid vv^\#\)이고 \(\gcd(u,v)=1\)이므로 \(u\mid v^\#\)이다. 대칭적으로 \(v\mid u^\#\)이다. 따라서 어떤 상수 \(c\ne0\)에 대해

\[
v=c\,u^\#.
\]

(2.2)에 다시 넣으면 \(|c|=1\)이다. 즉

\[
\boxed{
f=hu,\qquad g=\omega h u^\#,
\qquad \omega\in\mathbb T.
}
\tag{2.3}
\]

첫 번째 실선은 가능한 모호성을 공통 인자 \(h\)와 부분 zero flip \(u\mapsto u^\#\)으로 완전히 분류한다.

---

## 3. 두 번째 직선: partial flip의 차수 예산

\[
n:=\deg f=\deg g\le d-1,
\qquad
k:=\deg u,
\qquad
\deg h=n-k.
\]

(2.3)에 따라 회전선 위의 차이는

\[
D(t):=|f(\zeta t)|^2-|g(\zeta t)|^2
     =|h(\zeta t)|^2G_u(t),
\tag{3.1}
\]

\[
G_u(t):=|u(\zeta t)|^2-|u^\#(\zeta t)|^2.
\tag{3.2}
\]

여기서 \(D,G_u\in\mathbb R[t]\)이다.

### Lemma 3.1 — \(G_u\)의 비영 실근 수

\(G_u\not\equiv0\)이면

\[
\deg G_u\le2k-1,
\qquad
t\mid G_u,
\]

이므로 0이 아닌 서로 다른 실근은 최대 \(2k-2\)개이다.

**증명.** 상수항은 \(|u(0)|^2-|u^\#(0)|^2=0\)이다. 최고차항도 \(|u_k|^2-|\bar u_k|^2=0\)이므로 \(2k\)차 항이 소거된다. ∎

### Lemma 3.2 — 공통 인자 \(h\)의 실근 수

실수 \(t\)에 대해

\[
|h(\zeta t)|^2=0
\iff h(\zeta t)=0.
\]

따라서 \(|h(\zeta t)|^2\)의 0이 아닌 서로 다른 실근은 최대 \(n-k\)개이다. 다항식으로서의 차수는 \(2(n-k)\)이지만, 실수축에서는 켤레 두 인자가 같은 영점을 세므로 이 항을 \(2(n-k)\)로 과대계수하면 안 된다.

### Proposition 3.3 — partial flip 배제

\(G_u\not\equiv0\)이면 \(D\)의 0이 아닌 서로 다른 실근 수는 최대

\[
(n-k)+(2k-2)=n+k-2\le d+k-3.
\tag{3.3}
\]

그런데 \(D(s_\ell)=0\)인 서로 다른 비영 실수 \(s_\ell\)가 \(2d-4\)개 있다. \(k\le d-2\)이면

\[
d+k-3\le2d-5<2d-4,
\]

이므로 모순이다. 따라서 비자명한 경우에는 반드시

\[
n=k=d-1,
\qquad \deg h=0.
\tag{3.4}
\]

즉 partial flip은 모두 사라지고 full flip만 남는다.

### Lemma 3.4 — \(G_u\equiv0\)인 경우는 자명하다

\(G_u\equiv0\)이면

\[
u(\zeta t)u^\#(\zeta^{-1}t)
=
u^\#(\zeta t)u(\zeta^{-1}t).
\]

유리함수 \(R=u/u^\#\)에 대해

\[
R(\zeta t)=R(\zeta^{-1}t),
\qquad
R(\zeta^2z)=R(z).
\]

(1.1)에 의해 \(q:=\zeta^2\)의 위수는 무한이거나 \(d-1\)보다 크고, 특히 \(k\)보다 크다. \(q\)가 무한 위수이면 비영 유한 영점·극점의 궤도가 무한해질 수 없으므로 \(R\)의 영점·극점은 \(0,\infty\)에만 있을 수 있고, 이때 \(R(z)=cz^m\)이다. 불변성 \(R(qz)=R(z)\)은 \(q^m=1\)을 주므로 \(m=0\)이다. \(q\)의 유한 위수가 \(N>k\)이면 불변체는 \(\mathbb C(z^N)\)이고, 비상수 불변 유리함수의 reduced numerator 또는 denominator 차수는 적어도 \(N\)이다. 그런데 \(\deg u,\deg u^\#\le k<N\)이므로 역시 \(R\)은 상수이다. 따라서 \(u\)와 \(u^\#\)는 상수배이고, (2.3)의 \(f,g\)도 전역위상만큼만 다르므로 모호성은 자명하다. ∎

(3.4)와 Lemma 3.4를 합치면 모든 비자명 모호성은

\[
\boxed{g=\omega f^\#.}
\tag{3.5}
\]

---

## 4. full flip과 \(\operatorname{Gr}(2,d)\)

\(x=u+\mathrm i v\), \(u,v\in\mathbb R^d\)로 쓴다. 그러면

\[
f_{\bar x}=f_x^\#.
\]

\(x\)와 \(\bar x\)가 전역위상 동치인 것은 \(u,v\)가 실수 선형종속인 것과 동치이다. 따라서 비자명 full flip은 정확히

\[
[u\wedge v]\in\operatorname{Gr}(2,d)(\mathbb R)
\]

의 점이다. Plücker 좌표를

\[
p_{pq}=u_pv_q-u_qv_p
\]

로 둔다.

직접 전개하면

\[
|f_x(\zeta t)|^2-|f_{\bar x}(\zeta t)|^2
=-4\sum_{n=1}^{2d-3}d_n(p)t^n.
\tag{4.1}
\]

여기서 \(d_n\)은 Theorem A 앞에서 정의한 선형형식이다.

\[
P_p(t):=\sum_{n=1}^{2d-3}d_n(p)t^n
\]

라 하자. \(P_p(0)=0\)이고 \(P_p(s_\ell)=0\)가 \(2d-4\)개이므로

\[
P_p(t)=c\,t g(t)
\tag{4.2}
\]

인 상수 \(c\)가 존재한다. 여기서 \(c=0\) 가능성을 배제해야 단일 차트가 정당화된다.

---

## 5. q-Wronski 사상과 base-point 배제

두 실계수 다항식

\[
U(z)=\sum_{r=0}^{d-1}u_{r+1}z^r,
\qquad
V(z)=\sum_{r=0}^{d-1}v_{r+1}z^r
\]

에 대해

\[
\mathcal W_\zeta(U,V)(t)
:=
\frac{U(\zeta t)V(\zeta^{-1}t)-U(\zeta^{-1}t)V(\zeta t)}
     {(\zeta-\zeta^{-1})t}
\tag{5.1}
\]

를 둔다. 상수배와 지수 이동을 제외하면 (4.1)의 계수 벡터가 바로 이 multiplicative/q-Wronskian이다. 이는 Plücker 좌표에 선형이다.

### Lemma 5.1 — base-point wall의 정확한 분류

다음은 동치이다.

1. \(\mathcal W_\zeta\)가 \(\operatorname{Gr}(2,d)_\mathbb C\) 위에 decomposable base point를 갖지 않는다.
2. \(\sin(k\phi)\ne0\) for every \(k=1,\ldots,d-1\).
3. \(q:=\zeta^2\)의 위수가 무한이거나 \(d-1\)보다 크다.

**증명.** \(\mathcal W_\zeta(U,V)\equiv0\)이면 reduced 유리함수 \(R=U/V\)가

\[
R(\zeta t)=R(\zeta^{-1}t),
\qquad R(qz)=R(z)
\]

를 만족한다. \(q\)가 무한 위수이면 Lemma 3.4의 궤도 논증으로 \(R\)은 상수이다. \(q\)의 유한 위수가 \(N\)이면 불변체는 \(\mathbb C(z^N)\)이다. 따라서 비상수 reduced invariant의 차수는 적어도 \(N\)인데, \(U,V\)의 차수는 최대 \(d-1\)이므로 \(N>d-1\)이면 불가능하다. 반대로 \(N\le d-1\)이면 \(U=1,V=z^N\)이 독립인 base point를 준다. 마지막으로 \(q^k=1\iff\zeta^{2k}=1\iff\sin(k\phi)=0\)이므로 2와 3도 동치이다. ∎

따라서 (1.1) 아래에서는 독립인 \(U,V\)에 대해 \(\mathcal W_\zeta(U,V)\equiv0\)일 수 없다.

따라서 (4.2)에서 \(c\ne0\)이다. \(t\)의 계수를 비교하면

\[
d_1=\sin\phi\,p_{12}=c g_0\ne0.
\tag{5.2}
\]

(1.1)에서 특히 \(\sin\phi\ne0\)이고, \(g_0\ne0\)이다. 그러므로 fiber의 **모든** 점은

\[
p_{12}\ne0
\]

차트에 들어간다. 이는 단순한 generic-chart 선택이 아니라 fiber 전체에 대한 증명이다.

\(p_{12}=1\)로 정규화하면 (5.2)에서

\[
c=\frac{\sin\phi}{g_0}.
\]

(4.2)의 나머지 계수를 비교하여

\[
g_0d_n-g_{n-1}\sin\phi=0,
\qquad n=2,\ldots,2d-3,
\]

즉 표준 시스템을 얻는다.

반대로 표준 시스템의 실해는 \(p_{12}=1\)인 독립 실수벡터 \(u,v\)를 주고, (4.1)–(4.2)에 의해 모든 회전선 측정에서 \(x=u+\mathrm iv\)와 \(\bar x\)의 intensity가 같다. 실선에서는 자동으로 같다. \(p_{12}=1\)이므로 두 신호는 전역위상 동치가 아니다. 이로써 Theorem A의 동치가 증명된다.

---

## 6. 복소 차수와 중복도

(5.1)은 Plücker 공간의 선형사상으로부터

\[
\mathbf W_\zeta:
\operatorname{Gr}(2,d)
\longrightarrow
\mathbb P^{2d-4}
\]

를 유도한다. Lemma 5.1 때문에 base point가 없고, 따라서 이는 사상(morphism)이다. 또한

\[
\mathbf W_\zeta^*\mathcal O_{\mathbb P^{2d-4}}(1)
=\mathcal O_{\operatorname{Gr}(2,d)}(1),
\]

우변은 Plücker ample line bundle이다. 양의 차원 fiber가 있다면 그 안의 곡선에서 pullback line bundle의 차수가 0이 되어 ample성과 모순이므로 \(\mathbf W_\zeta\)는 유한하다. 정의역과 표적의 차원이 모두 \(2d-4\)이므로 상은 표적 전체이다.

따라서 일반 fiber의 스킴 길이는

\[
\int_{\operatorname{Gr}(2,d)}
 c_1\bigl(\mathcal O(1)\bigr)^{2d-4}
=
\deg\operatorname{Gr}(2,d)
=C_{d-2}.
\]

여기서 특수 표적에서도 길이가 같은지를 한 번 더 확인해야 한다. \(\operatorname{Gr}(2,d)\)는 smooth, 따라서 Cohen–Macaulay이고, 표적 \(\mathbb P^{2d-4}\)는 regular이다. 위 사상은 finite이며 정의역과 표적의 차원이 같으므로 miracle flatness에 의해 \(\mathbf W_\zeta\)는 finite flat이다. 국소적으로 말하면, regular local ring \(A=\mathcal O_{Y,y}\)의 parameter sequence는 finite extension \(B=\mathcal O_{X,x}\)에서도 parameter sequence이고, Cohen–Macaulay인 \(B\)에서는 regular sequence이다. 따라서 \(\operatorname{depth}_A B=\dim A\); Auslander–Buchsbaum에 의해 \(B\)는 \(A\)-free, 즉 flat이다. 그러므로 **모든** scheme-theoretic fiber의 길이가 동일하게 \(C_{d-2}\)이다.

표적점 \([tg(t)]\)은 첫 좌표 \(g_0\ne0\)인 affine chart에 있고, 원상의 모든 점은 \(p_{12}\ne0\) 차트에 있다. 이 두 chart에서 projective fiber ideal은 바로

\[
(g_0d_n-g_{n-1}\sin\phi:\ n=2,\ldots,2d-3)
\]

이다. 따라서 표준 시스템은 set-theoretic 축약에 그치지 않고 fiber를 **scheme-theoretically** 나타내며, 복소근의 중복도도 보존한다.

이 문단이 기대 복소 차수 \(C_{d-2}\)와 msolve/RUR의 근 수를 비교해 completeness를 점검할 수 있게 한다.

---

## 7. \(d=8,m=27\) 귀결

사용자가 보고한 기함 후보는

\[
\zeta=\frac{-13+84\mathrm i}{85},
\]

\[
R=(-7,-6,\ldots,6,7),
\]

\[
S=(-7,-6,-5,-4,-3,-2,-1,1,3,4,6,7).
\]

이다. \(2\Re\zeta=-26/85\)는 정수가 아닌 유리수이다. 만약 \(\zeta\)가 root of unity라면 \(\zeta+\zeta^{-1}\)는 유리 algebraic integer이므로 정수여야 하며 모순이다. 따라서 \(\zeta\), 특히 \(\zeta^2\), 는 무한 위수이고 (1.1)을 만족한다.

이 데이터로 재구축한 표준 시스템은

- 변수 12개: \(\alpha_3,\ldots,\alpha_8,\beta_3,\ldots,\beta_8\),
- 방정식 12개,
- 총차수 \((1,1,1,2,\ldots,2)\),
- 기대 복소 스킴 길이 \(C_6=132\)

이다. 동봉 스크립트는 같은 `.ms` 입력과 Gaussian-integer 프레임을 독립 생성하며

\[
\operatorname{rank}_{\mathbb Q}M_A^{\mathrm{ex}}=27
\]

을 exact 확인했다.

사용자가 보고한 msolve 결과

\[
\dim=0,
\qquad
\#V(\mathbb R)=0
\]

가 해당 입력에 대한 exact RUR+실근 격리 결과라면 Theorem A에 의해 곧바로

\[
\boxed{\mathrm{PR}(8)}
\]

즉 복소 8차원에서 27개의 측정벡터로 모든 신호를 전역위상까지 유일 결정하는 명시적 프레임의 존재가 성립한다. 별도의 “genericity” 가정이나 수치 안전거리 주장은 필요하지 않다.

정확히 말해 rank 27 검사는 인증서의 무결성과 측정 수의 비퇴화를 확인하는 독립 대조군이다. phase retrievability의 논리적 핵심은 표준 시스템의 실점 부재이다.

---

## 8. theorem-registry에 올리기 전 최소 체크리스트

1. `standard_system_d8.ms`의 SHA-256을 고정한다.
2. msolve 버전, 명령행, stdout/stderr, `.msout` 원문을 보존한다.
3. 출력이 `dim_flag=0`, `n_real=0`임을 parser와 육안으로 이중 확인한다.
4. 가능하면 RUR의 eliminant 차수와 quotient dimension이 132인지 확인한다. 특수 fiber의 중복 때문에 squarefree root 수가 132보다 작을 수 있으므로 “서로 다른 근 수”와 “스킴 길이”를 섞지 않는다.
5. 독립 빌더가 만든 `.ms` 파일과 사용자가 실행한 입력이 byte-identical인지 SHA-256으로 확인한다.
6. Gaussian-integer 프레임 JSON과 exact hcoord rank 27을 보존한다.
7. theorem registry에는 “표준 시스템 실해 0 → PR”의 일반 환원 정리와 d=8 exact 출력 경로를 함께 명시한다.

---

## 9. 예상 반론과 답

### “partial flip에서 공통 인자 \(h\)의 제곱 때문에 근을 두 배 세어야 하지 않는가?”

아니다. 실수 \(t\)에서 \(|h(\zeta t)|^2=0\)은 하나의 복소 방정식 \(h(\zeta t)=0\)과 동치이다. 서로 다른 실근은 \(\deg h\)개를 넘지 않는다. 중복도는 두 배가 될 수 있지만, 강제 논증은 서로 다른 샘플점의 개수를 센다.

### “표준 시스템이 한 chart만 보므로 다른 real point를 놓칠 수 있지 않은가?”

놓치지 않는다. fiber의 모든 비자명 점에서 \(c\ne0\), 따라서 \(d_1=cg_0\ne0\), 그래서 \(p_{12}\ne0\)가 강제된다. 이것이 q-Wronski base-point lemma를 명시해야 하는 이유다.

### “msolve가 affine system만 풀었으므로 projective infinity의 점을 놓치지 않는가?”

이 fiber에는 \(p_{12}=0\)인 projective 점이 없음을 (5.2)가 증명한다. 따라서 \(p_{12}=1\) affine chart가 fiber 전체이다.

### “복소 차수 132를 확인하지 않으면 실해 0 인증이 불완전하지 않은가?”

msolve가 ideal의 0차원성과 전체 real root isolation을 exact하게 인증한다면 실해 0 결론에는 차수 132 비교가 논리적으로 필수는 아니다. 다만 차수 비교는 누락된 방정식·잘못된 chart·parser 오류를 잡는 매우 강한 무결성 검사다.

---

## 10. 문헌 연결

고전 Wronski map의 실 위상도와 sign-imbalance는 Eremenko–Gabrielov 및 Soprunova–Sottile의 결과와 직접 연결된다. 다만 본 정리의 phase-retrieval 환원 자체는 그 실 위상도 공식을 사용하지 않는다. 필요한 것은 (i) q-Wronski의 base-point 부재, (ii) root-budget에 의한 full-flip 강제, (iii) 표준 fiber의 exact 실점 부재뿐이다.

- A. Eremenko, A. Gabrielov, *Degrees of real Wronski maps*, Discrete & Computational Geometry 28 (2002), 331–347.
- E. Soprunova, F. Sottile, *Lower bounds for real solutions to sparse polynomial systems*, Advances in Mathematics 204 (2006), 116–151.
