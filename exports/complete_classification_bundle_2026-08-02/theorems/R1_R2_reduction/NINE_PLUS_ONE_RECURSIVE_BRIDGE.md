# 결함 1 split-line 환원: d=7의 9+1 재귀 다리

작성일: 2026-08-02  
표기: 프로젝트 `CONVENTION.md`와 `GENERAL_TWO_LINE_REDUCTION.md`를 따른다.

## 0. 결론부터

기존 기록의 “이중 회전선은 강제 논증을 분할할 수 없다”는 평가는 **그대로는 맞지만,
불가능성 정리는 아니다.** 회전선의 `2d-4`점을

\[
(2d-5)+1
\]

로만 쪼개면 partial zero flip이 무제한으로 되살아나는 것이 아니라, 정확히 **한 층**만
추가된다. 그 층은 차원 `d-1`의 기존 q-Wronski fiber들로 환원된다.

따라서 `d=7, m=23`에서는 균형 분할 `5+5`보다

\[
13+9+1
\]

이 계산적으로 훨씬 낫다. 확인해야 할 복소 후보의 구조적 상한은

\[
C_{5}+9C_{4}=42+9\cdot14=168
\]

이다. 여기서

- `42`개는 full flip의 혼합 선형 절단,
- `9*14=126`개는 첫 회전선의 한 점을 선형인수 `h`가 흡수하는 partial flip 층

이다. 모든 계는 유리수 exact로 생성 가능하며, 최종 판정은 실근 유무다.

---

## 1. 구성

`d>=3`라 하자. 실선에는 서로 다른 실수

\[
r_1,\ldots,r_{2d-1}
\]

를 놓는다. 첫 회전선에는

\[
\zeta_1s_1,\ldots,\zeta_1s_M,
\qquad M=2d-5,
\]

둘째 회전선에는 한 점

\[
\zeta_2s_\ast
\]

을 놓는다. 여기서 `s_j,s_*`는 모두 비영 실수이고 첫 집합 안에서는 서로 다르다.
또

\[
\zeta_2s_\ast\ne\zeta_1s_j\qquad(1\le j\le M)
\]

를 가정한다. 첫 각에는

\[
(\mathrm{NR}_d):\quad \zeta_1^{2k}\ne1\qquad(1\le k\le d-1)
\]

을 가정한다.

전체 측정수는

\[
(2d-1)+(2d-5)+1=4d-5.
\]

---

## 2. 결함 `r`에 대한 일반 root-budget 부등식

실선의 `2d-1`개 측정이 같으면 일반 two-line 환원과 같이

\[
F=hu,\qquad G=\omega h u^\#,
\qquad |\omega|=1,
\]

로 쓸 수 있다. 다음과 같이 둔다.

\[
n=\deg F,\qquad k=\deg u,
\]

\[
a=(d-1)-n\ge0,\qquad b=n-k=\deg h\ge0.
\]

첫 회전선점이 `2d-4-r`개라고 하자. `H_{u,\zeta_1}`가 영다항식이 아니면
그 선에서 생길 수 있는 서로 다른 비영 실근 수는 많아야

\[
(\deg h)+(2\deg u-2)=b+2k-2=n+k-2.
\]

따라서

\[
2d-4-r\le n+k-2.
\]

`n=d-1-a`, `k=n-b`를 대입하면 정확히

\[
\tag{2.1}
2a+b\le r
\]

을 얻는다.

이 식은 split-line 복잡도의 회계표다.

- `a` 한 단위, 즉 전체 차수 `n`이 하나 내려가는 것은 예산을 2 소비한다.
- 공통인수 `h`의 차수 `b` 한 단위는 예산을 1 소비한다.

특히 **결함 1**, 즉 첫 선에 `2d-5`점을 두면

\[
2a+b\le1
\]

이므로 가능한 비자명 층은 오직

\[
(a,b)=(0,0),\quad(0,1)
\]

두 개뿐이다.

1. `(0,0)`: `n=k=d-1`, `h` 상수 — full flip.
2. `(0,1)`: `n=d-1`, `k=d-2`, `h` 선형 — 유일한 partial flip 층.

`H_{u,\zeta_1}\equiv0`인 경우는 `(NR_d)`와 유리함수 불변성 보조정리에 의해 전역위상
모호성뿐이다.

이것이 `9+1`이 특별한 이유다. 한 점만 옮기는 것은 single-line의 위상적 fiber를
깨는 최소 변형이면서, 추가되는 partial 층도 정확히 하나다.

---

## 3. full-flip 층

이 경우 `h`는 상수이고 `u`의 차수는 `d-1`이다. `u=U+iV`, `U,V in R[t]_{<=d-1}`로
쓰고 `p=U wedge V in Gr(2,d)(R)`라 하자.

첫 선의 `M=2d-5`점에서 intensity 차가 0이므로

\[
\mathcal W_{\zeta_1}(p)(t)
=tg(t)(c_0+c_1t),
\]

\[
g(t)=\prod_{j=1}^{2d-5}(t-s_j).
\]

즉 q-Wronski target의 한 점 fiber가 아니라 projective line의 역상이다. 둘째 선의
한 점은 추가 선형식

\[
\tag{3.1}
\mathcal W_{\zeta_2}(p)(s_\ast)=0
\]

을 준다.

따라서 full-flip 층은 `Gr(2,d)`의 상보차원 실 선형 절단이다. 복소수 위에서 횡단적이면
길이는

\[
\deg Gr(2,d)=C_{d-2}
\]

이다.

### 3.1 두 차트만으로 완전 피복

`c_0\ne0`이면 `t`의 계수 비교로

\[
\sin\varphi_1\,p_{12}=c_0g_0\ne0,
\]

따라서 `p_{12}\ne0`이다.

`c_0=0`이면 `c_1\ne0`이고 `t^2`의 계수 비교로

\[
\sin(2\varphi_1)\,p_{13}=c_1g_0\ne0,
\]

따라서 `p_{13}\ne0`이다. `(NR_d)`가 `sin(2varphi_1)\ne0`을 보장한다.

결론적으로 full-flip 전부는 `p12`와 `p13` 두 차트만 검사하면 된다.

### 3.2 `p12=1` 주차트의 정방 시스템

다음 표준 좌표를 쓴다.

\[
U=(1,0,a_3,\ldots,a_d)^T,
\qquad
V=(0,1,b_3,\ldots,b_d)^T.
\]

`tau=c_1/c_0`라 두면

\[
\tag{3.2}
g_0d_n^{(1)}-
\sin\varphi_1\bigl(g_{n-1}+\tau g_{n-2}\bigr)=0,
\quad n=2,\ldots,2d-3,
\]

여기에 둘째 선 방정식

\[
\tag{3.3}
\sum_{n=1}^{2d-3}d_n^{(2)}s_\ast^n=0
\]

을 붙인다. 미지수는

\[
a_3,\ldots,a_d,b_3,\ldots,b_d,\tau
\]

총 `2d-3`개이고 방정식도 `2d-3`개다.

### 3.3 `p13=1` 경계차트

다음 좌표를 쓴다.

\[
U=(1,a_2,0,a_4,\ldots,a_d)^T,
\qquad
V=(0,0,1,b_4,\ldots,b_d)^T.
\]

여기서는 이미 `p12=0`, `p13=1`이다. 첫 선 방정식은

\[
\tag{3.4}
g_0d_n^{(1)}-\sin(2\varphi_1)g_{n-2}=0,
\quad n=3,\ldots,2d-3,
\]

이고, 여기에 (3.3)을 붙인다. 첫 선만으로는 정방이고 둘째 선까지 넣으면 한 식이 더
많다. 실제 인증에서는 Gröbner basis가 `1`인지, 또는 real-radical/실근 검사가 빈
집합인지 확인하면 된다.

---

## 4. 유일한 partial-flip 층은 차원 `d-1` fiber의 재사용이다

이제

\[
n=d-1,\qquad k=d-2,\qquad\deg h=1
\]

이라 하자. 첫 회전선에서 root-budget이 정확히 포화되어야 하므로 다음이 강제된다.

1. `h(\zeta_1s_j)=0`인 인덱스 `j`가 정확히 하나 존재한다.
2. 나머지 `2d-6`점에서는 `H_{u,\zeta_1}=0`이다.
3. `h`의 영점과 `H`의 비영 실근은 겹치지 않는다.

즉 각 `j`에 대해

\[
\mathcal W_{\zeta_1}(U,V)(t)
=c\,t g_j(t),
\qquad
 g_j(t)=\prod_{\ell\ne j}(t-s_\ell),
\]

이고 이제 `U,V`의 차수는 `d-2` 이하다. 이것은 정확히 **차원 `d-1`의 표준 q-Wronski
fiber**다.

`(NR_d)`는 당연히 `(NR_{d-1})`를 포함하므로 이 fiber는

- `p12` 단일 차트에 완전히 들어가고,
- 0차원이며,
- scheme 길이가 `C_{d-3}`이다.

둘째 선점이 첫 선점과 겹치지 않으므로 `h(\zeta_2s_\ast)\ne0`이다. 따라서 둘째 선의
측정 일치는 추가로

\[
\tag{4.1}
\mathcal W_{\zeta_2}(U,V)(s_\ast)=0
\]

을 요구한다.

결론적으로 각 `j`마다 차원 `d-1` 표준 시스템에 단 하나의 실 다항식 (4.1)을
붙이면 된다. 전체 partial 후보의 복소 scheme 길이 상한은

\[
(2d-5)C_{d-3}.
\]

중요한 점은 이 층을 새로 처음부터 풀 필요가 없다는 것이다. 기존 차원 `d-1`의
Catalan fiber 해들을 그대로 재사용하고, 둘째 선 평가식 하나로 거르면 된다.

### 4.2 더 강한 사실: partial 층은 generic `s_*`에서 복소수 위에서도 사라진다

둘째 각에도

\[
(\mathrm{NR}_{d-1}):\quad \zeta_2^{2k}\ne1
\qquad(1\le k\le d-2)
\]

을 가정하자. 각 deletion fiber의 scheme support에 있는 plane `p`에 대해
`W_{zeta_2}(p)(t)`는 영다항식이 아니다. 실제로 영다항식이면 `p`가 차원 `d-1`
q-Wronski 사상의 decomposable base point가 되는데 `(NR_{d-1})`가 이를 배제한다.

이 다항식은 `t`를 인수로 갖고 차수가 `<=2d-5`이므로, 비영 복소근은 많아야
`2d-6`개다. deletion fiber는 `2d-5`개이고 각 scheme 길이는 `C_{d-3}`이므로,
모든 partial 층 가운데 하나라도 살아남게 하는 금지값 `s_* in C^times`의 수는
중복도를 무시한 상한으로

\[
\tag{4.2}
(2d-5)C_{d-3}(2d-6)
\]

이하이다. 특히 금지집합은 **유한**하다. 첫 선점과의 충돌값까지 제외해도 여전히
유한하므로, 그 밖의 정수 또는 유리수 `s_*`를 항상 고를 수 있다.

따라서 결함 1 구성에서 partial flip은 존재론적 장벽이 아니다. 첫 선과 `zeta_2`를
고정한 뒤 generic한 유리수 `s_*` 하나를 택하면 모든 partial ideal이 복소수 위에서도
unit ideal이 된다. 남는 본질적 문제는 full-flip의 `C_{d-2}`점 혼합 절단뿐이다.

계산적으로는 각 deletion Artin algebra `B_j`에서

\[
P_j(s):=\operatorname{Norm}_{B_j/\mathbb Q}
  \bigl(\mathcal W_{\zeta_2}(p)(s)\bigr)
\]

를 만들 수 있다. `P_j(s_*)!=0`이면 제`j` partial ideal은 복소수 위에서 비어 있다.
아홉 번의 실근 격리 대신 이 norm/resultant의 exact 비영성만 검사해도 된다.

---

## 5. 필요충분 판정 정리

### 정리 5.1 — 결함 1 split-line 환원

위 설정과 `(NR_d)` 아래에서 해당 `4d-5` 프레임이 phase retrievable일 필요충분조건은
다음 두 조건이 모두 성립하는 것이다.

1. full-flip 혼합 절단, 즉 (3.2)+(3.3)의 실해가 없고 `p13` 경계 (3.4)+(3.3)에도
   실해가 없다.
2. 모든 `j=1,...,2d-5`에 대해 차원 `d-1` deletion fiber와 (4.1)의 공통 실해가 없다.

**증명.** 실선 zero-flip 분해 뒤 식 (2.1)이 가능한 비자명 층을 full flip과 선형
partial flip으로 완전히 분류한다. §3과 §4는 각각 그 두 층의 측정 일치 조건을 정확히
표준 시스템으로 옮긴다. 역방향은 각 실해에서 `x=U+iV`와 그 zero-flip 파트너를 직접
구성하면 된다. ∎

---

## 6. `d=7`에서의 정확한 계산 예산

`d=7`이면

\[
2d-1=13,\qquad 2d-5=9,
\]

이므로 구성은 `13+9+1=23`이다.

### full flip

- `p12` 차트: 미지수 11개, 방정식 11개, 일반 복소 길이 `C_5=42`.
- `p13` 경계: 첫 선 시스템은 미지수 9개·방정식 9개이고 둘째 식 하나가 추가된다.

### partial flip

- deletion fiber가 9개.
- 각 fiber는 차원 6의 표준 시스템이며 길이 `C_4=14`.
- 각 fiber에 둘째 선 평가식 하나를 붙인다.
- 형식적 총 후보 상한은 `9*14=126`.
- 그러나 §4.2에 따라 generic한 `s_*`에서는 이 126개가 **모두 복소수 위에서 제거**된다.

따라서 균형 `5+5`에서 여러 차수층을 동시에 다루는 대신, 실질적으로는 full-flip의

\[
C_5=42
\]

점 혼합 절단만 상대하면 된다. exact 단계에서는 먼저 9개 partial ideal이 unit ideal인지
빠르게 확인하고, 그 뒤 full `p12/p13` 두 차트의 실근만 인증하면 된다.

---

## 7. 첫 exact 샘플: 126개 partial 후보의 완전 소멸

다음 유리 데이터로 생성한 `d=7` 예시를 exact SymPy 산술로 검사했다.

\[
\zeta_1=\frac{-7+24\mathrm i}{25},\qquad
\zeta_2=\frac{-13+84\mathrm i}{85},
\]

\[
S=(-6,-5,-4,-3,-2,-1,1,3,4),\qquad s_*=2.
\]

각 9개 deletion system에서 둘째 선 식을 빼면 다음이 모두 성립했다.

- exact grevlex Gröbner basis가 0차원이다.
- FGLM lex eliminant는 squarefree이고 차수가 정확히 `C_4=14`다.
- base fiber의 실근 수는 순서대로 `0,0,0,2,2,2,2,2,2`다.

그런데 둘째 선 평가식 하나를 다시 붙이면 **아홉 경우 전부 exact Gröbner basis가
`[1]`** 이다. 즉 base fiber에 실점이 있던 여섯 경우까지 포함하여, partial-flip
stratum은 모두 `C` 위에서 빈 집합이다. 계산은 약 5초였고 코드는
`verify_split_d7_example_partial.py`, 결과는
`split_d7_example_partial_certificate.json`에 저장했다.

이 예시는 §4.2의 generic 소멸이 실제 탐색에서도 매우 값싼 전처리임을 보여준다.

---

## 8. 연구상 의미

1. **기존 막힘 하나가 해제됐다.** “이중 회전선은 불가”가 아니라 “임의 분할은 강제
   정리가 복잡해진다”가 정확한 문장이다. 결함 1 분할은 복잡도가 닫힌다.
2. **d=6 정리가 d=7의 하위층 검증기로 재사용된다.** partial 층이 바로 차원 6의
   Catalan-14 fiber이며, generic `s_*` 하나가 그 유한집합 전체를 복소수 위에서
   제거한다.
3. **single-line의 sign-imbalance 벽을 최소한으로 비튼다.** full-flip 조건이 한
   q-Wronski point fiber가 아니라 두 각의 선형형식이 섞인 상보차원 절단으로 바뀐다.
   다만 이 혼합 절단의 실 위상 degree가 0인 component에 실제로 들어가는지는 계산으로
   판정해야 한다. 이것은 새 탐색의 첫 번째 필터다.
4. **일반 재귀가 보인다.** 결함 `r`에서는 가능한 층이 `2a+b<=r`로 분류된다.
   `r=1`이 유일하게 두 층만 남기는 최소 변형이다.

---

## 9. 즉시 실행할 exact 파이프라인

1. 작은 피타고라스 각 `zeta_1,zeta_2`와 정수 `S_1`, `s_*`를 고른다.
2. `p12` full system을 수치/정확 판정해 실해 수를 센다.
3. 실해 0이면 `p13` 경계의 실해 부재를 확인한다.
4. 9개 deletion system에 둘째 평가식을 붙여 모두 실해 0인지 확인한다.
5. 마지막으로 Gaussian-integer frame을 만들고 `rank_R L_A=23`을 exact 확인한다.

동봉한 `generate_split_9plus1_systems.py`가 2–4의 msolve 입력을 자동 생성한다.
