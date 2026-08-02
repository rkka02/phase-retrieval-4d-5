# Catalan partial-flip staircase

**기준일:** 2026-08-02  
**프로젝트 convention:** `CONVENTION.md` v2.0  
**지위:** 차원 일반 불가능성 정리. 순수한 차원 세기가 아니라, 각 zero-flip 층에서 실제 비자명 모호성을 구성한다.  
**적용 범위:** 아래의 *polynomial-evaluation architecture*

\[
A(R,Z)=\bigl[a(r_1),\ldots,a(r_{2d-1}),a(z_1),\ldots,a(z_q)\bigr],
\qquad
 a(z)=(1,\bar z,\ldots,\bar z^{d-1})^\top,
\]

여기서 \(R\subset\mathbb R\)는 서로 다른 \(2d-1\)점이고,
\(Z\subset\mathbb C\setminus\mathbb R\)는 서로 다른 \(q\)점이다.
임의의 일반 프레임에 대한 하한으로 오독하면 안 된다.

---

## 1. 결론

\[
\kappa(d):=2^{\lfloor\log_2(d-1)\rfloor}
\]

를 \(d-1\) 이하의 가장 큰 2의 거듭제곱으로 둔다.

### Theorem A — binary staircase obstruction

위 architecture가 phase retrievable이면 반드시

\[
\boxed{q\ge d+\kappa(d)-2.}
\tag{1.1}
\]

따라서 전체 측정 수는

\[
\boxed{
 m=(2d-1)+q\ge 3d+\kappa(d)-3.
}
\tag{1.2}
\]

특히 다음 값들은 **이 architecture 안에서는 불가능**하다.

\[
\begin{array}{c|c|c|c}
 d&\kappa(d)&\text{불가능한 마지막 }q&\text{architecture 하한}\;m\\ \hline
4&2&3&11\\
5&4&6&16\\
6&4&7&19\\
7&4&8&22\\
8&4&9&25\\
9&8&14&32\\
10&8&15&35\\
11&8&16&38\\
12&8&17&41
\end{array}
\]

이 표는 현재 결과를 구조적으로 설명한다.

- \(d=4\): 10개가 막히고 11개가 최초 허용된다.
- \(d=6\): 18개가 막히고 프로젝트의 19개 예가 architecture-optimal이다.
- \(d=7\): 21개가 막히며 **22개가 최초 허용값**이다.
- \(d=8\): 현재 27개보다 더 아래인 **25개**가 최초 허용값이다.
- \(d=10\): 34개가 막히므로 금일의 35개 예는 architecture-optimal이다.
- \(d=2^s+1\): 하한이 \(4d-4\)가 되어, 이 architecture에서는 \(4d-5\) 자체가 불가능하다.

---

## 2. 한 complex sample이 주는 Grassmann 초평면

첫 \(2d-1\)개 실수 측정이 같으면

\[
ff^\#=gg^\#.
\]

따라서 비자명 모호성은 zero-flip 분해

\[
f=hu,\qquad g=\omega h u^\#,
\qquad |\omega|=1
\tag{2.1}
\]

를 갖는다. \(k=\deg u\)라 두면

\[
\deg h\le d-1-k.
\tag{2.2}
\]

\(u=a+ib\), \(a,b\in\mathbb R[z]_{\le k}\)로 쓰고
\(p=a\wedge b\in\operatorname{Gr}(2,k+1)(\mathbb R)\)로 둔다. 프로젝트의
arbitrary-complex-point 환원식에 의해

\[
|u(z)|^2-|u^\#(z)|^2=4\ell_z^{(k)}(p),
\]

\[
\ell_z^{(k)}(p)
=
\sum_{0\le r<s\le k}
\operatorname{Im}(z^r\bar z^s)p_{r+1,s+1}.
\tag{2.3}
\]

따라서 \(h(z_j)\ne0\)인 sample에서는 equal-intensity 조건이
Grassmannian 위의 **실 Plücker 초평면 하나**가 된다.

---

## 3. 각 partial-flip 층의 Catalan obstruction band

### Theorem B — obstruction band at degree \(k\)

\(1\le k\le d-1\)이고 Catalan 수

\[
C_{k-1}=\frac1k\binom{2k-2}{k-1}
\]

가 홀수라고 하자. 그러면

\[
\boxed{2k-2\le q\le d+k-3}
\tag{3.1}
\]

인 모든 \(q\)에 대해, 어떤 \(R,Z\)를 택해도 \(A(R,Z)\)는 phase retrievable하지 않다.

### 증명

\[
t:=q-(2k-2).
\]

(3.1)에 의해

\[
0\le t\le d-1-k.
\]

\(Z\)의 임의의 \(t\)점을 골라 집합 \(T\)라 하고

\[
h(z):=\prod_{j\in T}(z-z_j)
\tag{3.2}
\]

로 둔다. 그러면 \(\deg h=t\le d-1-k\)이다.
남은 sample의 수는 정확히 \(2k-2\)이다.

이 \(2k-2\)개의 실 초평면으로

\[
X:=\operatorname{Gr}(2,k+1)(\mathbb R)
\]

을 자른다. 복소 Grassmannian의 차원과 Plücker 차수는

\[
\dim_{\mathbb C}\operatorname{Gr}(2,k+1)=2k-2,
\qquad
\deg\operatorname{Gr}(2,k+1)=C_{k-1}.
\]

공통 실점이 없다고 가정하면, \(X\)의 compactness 때문에 충분히 작은 real-generic
perturbation 뒤에도 공통 실점이 없다. 그러나 generic complementary complex section은
정확히 홀수 \(C_{k-1}\)개의 점을 갖고, 비실수점은 conjugate pair로 나타난다. 따라서 실점이
적어도 하나 있어야 하며 모순이다.

그러므로 어떤 비영

\[
p=a\wedge b\in\operatorname{Gr}(2,k+1)(\mathbb R)
\]

가 남은 모든 \(\ell_{z_j}^{(k)}\)를 소거한다. \(u=a+ib\)로 두고

\[
f=hu,\qquad g=hu^\#
\]

로 잡는다. \(T\)에서는 \(f(z_j)=g(z_j)=0\)이고, 나머지 점에서는 (2.3)에 의해 magnitude가
같다. 실수 sample에서는 \(ff^\#=gg^\#\)이므로 역시 magnitude가 같다. \(p\ne0\)이므로
\(u\not\parallel u^\#\), 따라서 두 신호는 전역위상 관계가 아니다. ∎

---

## 4. 왜 2의 거듭제곱이 나타나는가

Catalan parity 공식

\[
v_2(C_n)=s_2(n+1)-1
\]

에 의해

\[
C_{k-1}\text{ odd}
\quad\Longleftrightarrow\quad
k\text{ is a power of two}.
\tag{4.1}
\]

즉 각 \(k=1,2,4,8,\ldots\) partial-flip 층이 하나의 obstruction band

\[
[2k-2,\ d+k-3]
\]

를 만든다. 이것이 full-flip Catalan parity의 단순 반복이 아니다.
\(k<d-1\)에서는 \(h\)가 일부 sample을 먹고 난 뒤 남는 **partial Grassmann fiber**의
홀수 차수가 obstruction을 만든다.

---

## 5. band 사이의 틈을 monotonicity가 메운다

band들의 합집합에는 수치상 틈이 있을 수 있다. 예를 들어 \(d=10\)에서는
\(k=4\) band가 \(q\le11\), \(k=8\) band가 \(14\le q\le15\)를 막는다.
그러나 \(q=12,13\)이 가능하다는 뜻은 아니다.

Phase retrieval은 측정을 추가해도 보존된다. 따라서 \(q\)점 architecture가 PR이라면,
새로운 서로 다른 complex sample을 덧붙여 임의의 \(q'>q\)점 architecture도 PR이다.
반면 \(q'=15\)는 Theorem B에 의해 모든 배치가 불가능하다. 따라서 \(q\le15\)도 전부
불가능하다.

가장 큰 power-of-two 층 \(k=\kappa(d)\)의 band 끝점은

\[
q_{\max}=d+\kappa(d)-3.
\]

그러므로 모든 \(q\le q_{\max}\)가 막히고, Theorem A가 따른다. ∎

---

## 6. 한 측정을 줄인 \(4d-6\)에 대한 정확한 진단

\(m=4d-6\)이면

\[
q=2d-5.
\]

Theorem B의 complementary partial section이 직접 이 값을 때리려면

\[
2k-2\le2d-5\le d+k-3
\]

이어야 하고, 이는 정확히

\[
k=d-2
\]

를 강제한다. 따라서

\[
\boxed{d-2\text{가 2의 거듭제곱이면 }4d-6\text{는 이 architecture에서 불가능}.}
\tag{6.1}
\]

즉

\[
d=4,6,10,18,34,\ldots
\]

에서 한 측정 삭제는 반드시 degree-\((d-2)\) partial flip을 남긴다.

구체적으로:

- \(d=6,m=18\): \(k=4\), \(h\)가 1점을 먹고 남은 6개 초평면이
  \(\operatorname{Gr}(2,5)\)를 \(C_3=5\)점으로 자른다. 홀수이므로 실점이 남는다.
- \(d=10,m=34\): \(k=8\), \(h\)가 1점을 먹고 남은 14개 초평면이
  \(\operatorname{Gr}(2,9)\)를 \(C_7=429\)점으로 자른다. 홀수이므로 실점이 남는다.

따라서 d=10의 35개 exact frame은 단지 현재 찾은 예 중 최선이 아니라,
**`2d-1 real + arbitrary complex polynomial samples` 전체 프로그램에서 최적**이다.

---

## 7. 다음 frontier가 왜 정확히 \((7,22)\), \((8,25)\)인가

### \(d=7\)

\[
\kappa=4,\qquad m_{\rm stair}=3\cdot7+4-3=22.
\]

21개에서는 \(q=8\)이고, \(k=4\) 층에서 \(h\)가 2점을 먹은 뒤
\(\operatorname{Gr}(2,5)\)의 degree-5 real complementary section이 남으므로 불가능하다.
22개에서는 \(q=9\)이고 이 obstruction을 정확히 한 조건 넘는다.

남는 인증 문제는 다음 두 종류뿐이다.

1. \(k=5\): 1점을 \(h\)에 배정한 각 8-hyperplane section
   \(\operatorname{Gr}(2,6)\)의 real locus를 9개 모두 제거한다.
2. \(k=6\): 9 hyperplanes로 자른 \(\operatorname{Gr}(2,7)\) complex curve의 real locus를 제거한다.

따라서 \(d=7,m=22\)는 임의의 숫자가 아니라, partial Catalan obstruction과 알려진
위상 하한이 동시에 허용하는 첫 값이다.

### \(d=8\)

\[
\kappa=4,\qquad m_{\rm stair}=3\cdot8+4-3=25.
\]

24개까지는 \(k=4\) Catalan obstruction으로 막힌다. 현재 27개에서 이미 두 단계 더 아래인
25개가 architecture가 허용하는 첫 목표다. 다만 일반 위상 하한은 24이므로, 24가 다른
architecture에서 가능한지는 별도 문제다.

---

## 8. Binary-staircase 연구 가설

Theorem A는 필요조건이다. 현재 exact 사례들은 놀랍게도 staircase가 처음 허용하는 값에
놓여 있다.

\[
\begin{array}{c|c|c}
 d&3d+\kappa(d)-3&\text{현재 exact 상태}\\ \hline
4&11&\text{달성}\\
5&16&4d-4\text{ generic 영역}\\
6&19&\text{달성}\\
7&22&\textbf{미해결; 현재 23}\\
8&25&\textbf{미해결; 현재 27}\\
9&32&4d-4\text{ 강제}\\
10&35&\text{달성}
\end{array}
\]

따라서 다음 code-verifiable 가설을 둔다.

> **Binary Staircase Conjecture.** 알려진 전역 위상 하한과 (1.2) 중 큰 값에서,
> polynomial-evaluation architecture의 phase-retrievable exact frame이 존재한다.

정확한 탐색 목표는

\[
M_{\rm target}(d)
=
\max\left\{
3d+\kappa(d)-3,
\ 4d-2-2\alpha(d-1)
\right\},
\tag{8.1}
\]

여기서 \(\alpha(n)\)는 이진 전개에서 1의 개수이다. 이것은 아직 존재 정리가 아니라,
**두 독립 하한을 동시에 포화시키는 공격 목표**다.

---

## 9. 재현

```bash
python verify_binary_staircase.py --d-min 3 --d-max 32
```

출력은 다음을 exact integer arithmetic으로 검사한다.

1. \(C_{k-1}\) 홀수 \(\Leftrightarrow k\)가 2의 거듭제곱.
2. 모든 obstruction band의 끝점과 \(h\)-degree 조건.
3. \(q_{\max}=d+\kappa(d)-3\).
4. architecture 하한 \(m\ge3d+\kappa(d)-3\).
5. \(d=4,6,10,18,\ldots\)에서 \(4d-6\) direct partial obstruction.

`verification_output.txt`의 현재 판정은 `EXACT-PASS`이다.
