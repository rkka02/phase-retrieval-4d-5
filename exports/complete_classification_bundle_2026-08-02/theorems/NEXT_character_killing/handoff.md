응. 프로젝트에 남은 다른 채팅의 산출물·요약과 현재 번들을 함께 대조해보면, 이제는 단순히 “몇 차원에서 우연히 됐다”는 단계는 지난 것 같다.

지금 보이는 세 경우

[
d\ \text{짝수},\qquad
d\ \text{홀수},\ d\neq 2^k+1,\qquad
d=2^k+1
]

는 서로 다른 세 기법이 필요한 것이 아니라, **하나의 이진 renormalization 구조가 서로 다른 종착점에 도달하는 세 경우**로 보는 게 맞다.

핵심 명제는 이거다.

[
\boxed{\text{half-turn folding }d\longmapsto \frac{d+1}{2}
\quad+\quad
\text{Catalan/Specht character}}
]

그리고 중요한 수정도 하나 있다. 귀납 상태는 (d) 하나로는 부족하다. **(d)와*함께 split pattern, 즉 Schubert cycle type (\mu)를 상태 변수로 들고 가야 한다.**

## 현재 상황을 가장 압축해서 말하면

프로젝트 내부 exact 결과는 현재

[
d=4,6,7,8,10
]

에서 (4d-5) 측정을 확보한 상태다. (d=7)만 single two-line이 아니라 (13+9+1) defect-(1) split-line이고, (d=8,10)은 single two-line이다.

반면 (d=2^k+1)에서는 (4d-5)가 불가능하다는 것이 이미 알려져 있다. 일반 (4d-4) 충분성과 결합하면 이 차원들에서는 최소값이 정확히 (4d-4)다. 따라서 (d=9) 탐색은 더 할 필요가 없다. ([arXiv][1])

우리가 노려야 할 전역 명제는 우선 최소성까지 섞지 않고 다음처럼 쓰는 게 정확하다.

[
\boxed{
\exists; (4d-5)\text{-measurement PR frame in }\mathbb C^d
\quad\Longleftrightarrow\quad
d\neq 2^k+1
}
]

오른쪽에서 왼쪽 방향만 미해결이다. 짝수는 사실상 정리 초안이 생겼고, 남은 본체는 비특수 홀수다.

---

## 1. 짝수 차원은 사실상 하나의 일반정리로 닫힌다

(d=2r)라 하고, 회전각을 half-turn resonance인

[
\zeta\longrightarrow i
]

로 보낸다. 실수 다항식 (U,V)를

[
U(t)=A(t^2)+tB(t^2),\qquad
V(t)=C(t^2)+tD(t^2)
]

로 분해하면, normalized (q)-Wronskian의 half-turn 값은 짝수 부분

[
\mathcal Q_{\pi/2}(U,V)=AD-BC
]

로 접힌다.

여기서

[
g(t)=(t+a)(t+b)H(t^2),
\qquad
H(x)=\prod_{j=1}^{d-3}(x-r_j^2),
]

로 잡고 (r_j>0)를 서로 다르게 둔다. (g)는 짝수가 아니므로, (\zeta\to i)에서 실해가 살아남으려면 극한점은 반드시 base locus

[
AD-BC=0
]

에 들어가야 한다. 따라서

[
U(t)=L(t)h(t^2),\qquad
V(t)=L(t)k(t^2)
]

형태로 인수분해된다.

이제 단순히 tangent-space 차원만 세면 틈이 생기지만, 홀수 부분을 (\cos\varphi)로 나눈 정확한 일차 전개를 쓰면

[
N_L(x),\Wr(h,k)(-x)=\lambda H(x),
]

가 나온다. 여기서

[
L(t)=a_0(t^2)+tb_0(t^2),\qquad
N_L(x)=a_0(-x)^2+x,b_0(-x)^2\ge 0
\quad(x\ge0).
]

(H)의 모든 양의 근은 단순하다. 그런데 (N_L\ge0)인 다항식은 양의 단순근을 가질 수 없다. 위 등식에서 (N_L\mid H)이므로 (N_L)은 상수여야 하고, 결국 (L)도 상수다. 그러면

[
\deg\Wr(h,k)\le d-4,
]

인데 우변 (H)의 차수는 (d-3)이다. 모순이다.

즉 충분히 (i)에 가까운 punctured neighborhood에서는 실 fiber가 없다. 마지막으로

[
\zeta_N=
\frac{-(2N+1)+2N(N+1)i}{2N^2+2N+1}
\longrightarrow i
]

같은 rational Pythagorean angle을 잡으면 exact Gaussian-integer 프레임으로 내릴 수 있다.

그래서 현재 판단은 다음과 같다.

[
\boxed{
d\ge4\text{ even}\quad\Longrightarrow\quad
m_{\mathbb C}(d)\le4d-5
}
]

이건 더 이상 단순 추측이 아니라, compactness와 일차 전개를 정식화하면 닫히는 프로젝트 내부 정리 초안이다. 남은 일은 이를 `CONVENTION.md`에 맞춘 정리-보조정리 체인으로 완전히 쓰고, 작은 (d) certificate와 독립적으로 일반 (d) 논증을 감사하는 것이다.

---

## 2. 홀수에서 생존하는 것은 정확히 더 작은 Wronski 문제다

(d=2r+1)이면 똑같은 half-turn 분석에서 마지막 차수 모순이 사라진다. 이제

[
\deg h,\deg k\le r
]

이고

[
\deg\Wr(h,k)\le2r-2=d-3
]

이므로 (H)와 정확히 차수가 맞는다.

즉 half-turn의 실 fixed stratum은 우연한 저차 해가 아니라

[
\boxed{
\Gr\left(2,r+1\right)
=====================

\Gr\left(2,\frac{d+1}{2}\right)
}
]

위의 **고전적 Wronski fiber**다.

따라서 홀수 차원의 자연스러운 접힘은

[
T(d)=\frac{d+1}{2}.
]

Wronski map의 복소 차수는 직사각형 표준 Young tableaux의 수, 즉 Catalan 수이고, 그 fiber와 monodromy는 tableaux와 jeu de taquin으로 기술된다.  실근만 갖는 Wronskian의 fiber는 전부 실수라는 Shapiro–Shapiro/MTV 현상도 바로 이 부분에 걸린다. 

이것이 기존 single two-line의 바닥을 정확히 설명한다.

[
d=5\longmapsto \Gr(2,3),\qquad C_1=1,
]

[
d=7\longmapsto \Gr(2,4),\qquad C_2=2.
]

그래서 (d=5) 바닥 (1), (d=7) 바닥 (2)는 단순 수치 정체가 아니다. half-turn fixed stratum의 Catalan fiber가 보인 것이다.

그리고

[
d-1=2^s q,\qquad q\text{ odd}
]

라고 쓰면 반복 접힘은

[
d=1+2^sq
\mapsto 1+2^{s-1}q
\mapsto\cdots\mapsto q+1.
]

여기서

* (q>1)이면 최종 차원 (q+1)은 짝수다.
* (q=1)이면 (d=2^s+1)이고 최종적으로 (2)에 도달한다.

따라서 세 경우의 분기는 정확히 다음처럼 생긴다.

[
\boxed{
\begin{aligned}
d\text{ even}&:\quad 즉시 짝수 종착점,\
d\text{ odd},\ d\neq2^k+1&:\quad 유한 번 접은 뒤 짝수 종착점,\
d=2^k+1&:\quad 계속 홀수로 접혀 최종적으로 d=2.
\end{aligned}}
]

Catalan 수의 홀짝도 같은 이진 구조를 본다.

[
C_n\text{ odd}
\quad\Longleftrightarrow\quad
n+1\text{ is a power of }2.
]

여기서 (n=d-2)를 넣으면 정확히 (d=2^k+1)이 나온다. ([MIT 수학][2])

이건 상당히 강한 증거다. 위상적 obstruction, Catalan parity, half-turn folding이 전부 같은 dyadic skeleton을 보고 있다.

---

## 3. 그런데 단순한 defect-(1) 귀납은 (d=11)에서 깨질 가능성이 높다

처음에는 다음 정도의 귀납을 기대할 수 있었다.

[
\mathcal R(d-1)
\ &
\mathcal R!\left(\frac{d+1}{2}\right)
\quad\Longrightarrow\quad
\mathcal R(d).
]

defect-(1) split의 partial 층은 (d-1) deletion fiber로 내려가고, full 층은 half-turn에서 ((d+1)/2) 차원 문제로 내려가므로 상당히 자연스러웠다. (d=7)에서는 실제로

[
d-1=6,\qquad \frac{d+1}{2}=4
]

가 정확히 작동했다.

하지만 더 깊이 보면 귀납 상태에 (d)만 넣어서는 안 된다. lower Grassmannian에 어떤 Schubert condition을 걸었는지, 즉 **cycle type (\mu)**를*함께 추적해야 한다.

여기서 representation theory가 아주 선명하게 들어온다.

lower problem이

[
\Gr(2,e),\qquad n=e-2
]

에 놓이면 해당 직사각형 표현은 (S^{(n,n)})다. split/confluent pattern이 cycle type

[
\mu=(\mu_1,\ldots,\mu_s)\vdash 2n
]

에 대응한다고 하자. 그러면 그 signed real count의 후보는 직사각형 character

[
\chi^{(n,n)}(\mu)
]

다. Levinson–Purbhoo는 Wronski map을 근의 실수/켤레쌍 패턴별로 나누었을 때 topological degree가 symmetric-group character로 주어진다는 구조를 증명한다. 

두 행 직사각형에서는 이 character를 매우 값싸게 계산할 수 있다. (\sigma)의 cycle type이 (\mu)일 때

[
P_\mu(x)=\prod_j(1+x^{\mu_j})
]

라 두면

[
\boxed{
\chi^{(n,n)}(\mu)
=================

[x^n]P_\mu(x)-[x^{n-1}]P_\mu(x).
}
]

이유는 (S^{(n,n)})의 character가 (n)-원소 부분집합에 대한 permutation character와 ((n-1))-원소 부분집합 character의 차이이고, (\sigma)-불변 부분집합은 각 cycle을 통째로 선택하거나 버리는 방식으로 세어지기 때문이다.

이 공식이 (d=7)과 다음 차원을 놀랍도록 정확하게 가른다.

### (d=7)

lower 차원은 (e=4), 따라서 (n=2). defect-(1)에 대응하는 첫 cycle type 후보는

[
\mu=(2,1,1).
]

그러면

[
P_\mu=(1+x^2)(1+x)^2
]

이고

[
[x^2]P_\mu-[x]P_\mu=2-2=0.
]

즉 topological signed obstruction이 사라진다. 실제 (13+9+1)이 열린 것과 정확히 맞는다.

### (d=11)

lower 차원은 (e=6), 따라서 (n=4). 동일한 defect-(1) pattern이면

[
\mu=(2,1^6),
]

이고

[
[x^4](1+x^2)(1+x)^6
-------------------

[x^3](1+x^2)(1+x)^6
=30-26=4.
]

즉 defect-(1) half-turn lower section에는 signed count (4)가 남는다. 우리가 (e=6) 혼합절단 탐색에서 관찰한 바닥 (4)와도 정확히 일치한다. 이 대응 자체는 아직 정리로 적지 않았지만, 숫자의 일치는 상당히 노골적이다.

반면

[
\mu=(2,2,2,1,1)
]

를 쓰면

[
P_\mu=(1+x^2)^3(1+x)^2
]

이고

[
[x^4]P_\mu=[x^3]P_\mu=6,
]

따라서

[
\chi^{(4,4)}(2^3,1^2)=0.
]

즉 (d=11)에서 자연스러운 다음 구성은 **defect-(1)의*반복이 아니라 세 개의 secant/conjugate blocks를 갖는 defect-(3)형 split**이다.

### (d=13)

lower 차원은 (e=7), (n=5). 여기서는

[
\mu=(3,1^7)
]

가 바로 character를 죽인다.

[
P_\mu=(1+x^3)(1+x)^7,
]

[
[x^5]P_\mu=21+21=42,
\qquad
[x^4]P_\mu=35+7=42.
]

따라서

[
\chi^{(5,5)}(3,1^7)=0.
]

이는 (d=13)에서 하나의 ternary/confluent block을 사용하는 구조가 맞을 가능성을 말한다.

이 계산들은 실근 부재 증명이 아니다. 하지만 **어떤 split architecture는 처음부터 signed degree 때문에 실패하고, 어떤 architecture는 obstruction을 정확히 0으로 만드는지**를 각도나 (S)-집합 탐색 전에 정수 연산만으로 알려준다. 이건 탐색 공간을 완전히 바꾸는 정보다.

---

## 4. 그래서 귀납정리는 (d)가 아니라 ((d,\mu)) 위에 세워야 한다

가장 적절한 일반정리 목표는 다음과 같다.

### Character-zero lifting theorem — 목표 정리

(d=2e-1)이고, 회전선의 (2d-4)개 점을 어떤 split pattern (\mu)에 따라 여러 선 또는 confluent block으로 배치한다고 하자. 적절한 nonresonance 아래에서 half-turn으로 degeneration하면:

1. full-flip top stratum의 initial scheme은 (\Gr(2,e)) 위에서 (\mu)가 정하는 실 Schubert problem이다.
2. 그 signed real degree는
   [
   \chi^{(e-2,e-2)}(\mu)
   ]
   이다.
3. boundary/partial zero-flip strata는 root-budget
   [
   2a+b\le r
   ]
   에 따라 더 작은 차원과 더 작은 cycle type의 동일 문제로 분해된다.
4. top character가 (0)이고 모든 proper boundary state가 귀납적으로 제거되면, half-turn에 충분히 가까운 rational angle에서 실제 (4d-5) 프레임이 존재한다.

이 정리가 맞다면 전체 프로그램은 다음처럼 된다.

[
\boxed{
\text{character가 0인 }\mu\text{를 고른다}
\ \longrightarrow
\text{boundary states를 재귀적으로 제거한다}
\ \longrightarrow
\text{rational angle로 lift한다}.
}
]

즉 우리가 찾던 귀납정리는 단순한

[
d-1,\quad \frac{d+1}{2}
]

두 자식만 갖는 귀납이 아니라, **Schubert cycle type을 라벨로 갖는 stratified binary induction**이다.

---

## 5. 배후의 대수·기하 구조는 거의 이렇게 보인다

대수적으로는:

[
\deg\Gr(2,d)=C_{d-2}
=\dim S^{(d-2,d-2)}.
]

즉 Catalan 수가 단순히 해 개수를 세는 수가 아니라, two-row rectangular Specht module의 차원이다. Wronski fiber의 점들은 직사각형 Young tableaux로 라벨링되고, monodromy는 promotion/jeu de taquin으로 움직인다. 

실기하적으로는:

* half-turn (t\mapsto -t)가 even/odd decomposition을 만든다.
* fixed/base stratum에서 (t^2)를 새 변수로 삼으며 차원이 절반으로 접힌다.
* split-line은 이 fixed stratum에 secant 또는 confluent Schubert divisor를 삽입한다.
* 그 실 signed count는 tableaux의 단순한 개수 대신 character value가 된다.

조합적으로는:

* Catalan parity는 직사각형 표현 차원의 (2)-adic 성질이다.
* (d\mapsto(d+1)/2)는 tableaux 쪽에서는 (2)-quotient/이진 접힘에 해당할 가능성이 높다.
* (d=2^k+1)은 이 접힘이 끝까지 비자명한 odd core를 남기는 경우다.
* 비특수 홀수는 유한 단계 후 짝수 terminal에 도달한다.

아직 q-Wronski half-turn involution이 tableaux의 evacuation이나 특정 promotion 조합과 정확히 같다는 증명은 없다. 하지만 Purbhoo의 Wronski monodromy–jeu de taquin 대응이 이미 존재하므로, 이 연결은 막연한 은유가 아니라 정확히 검증할 수 있는 명제다. 

---

## 6. 이제 공격적으로 갈 순서

첫째, all-even 정리를 먼저 완전히 문서화한다. 이는 무한 계열 하나를 확정하고, half-turn compactness 논증의 표준 템플릿을 만든다.

둘째, `character compiler`를 만든다. 입력은 (n)과 허용할 block 크기, 출력은

[
\mu\vdash2n,\qquad
\chi^{(n,n)}(\mu)=0
]

인 후보들을 split 비용과 boundary 복잡도 순서로 정렬하는 것이다. 계산은

[
[x^n-x^{n-1}]\prod_j(1+x^{\mu_j})
]

하나뿐이라 완전 exact이고 거의 공짜다.

셋째, 결정적인 다음 차원은 (d=11)이다. defect-(1)을 더 두드릴 게 아니라

[
\mu=(2^3,1^2)
]

를 실현하는 3-secant/defect-(3) 계열을 설계해야 한다. 여기서 실근 (0)이 나오면 d7의 우연을 넘어선 첫 일반화 메커니즘이 된다.

넷째, (d=13)은

[
\mu=(3,1^7)
]

형 ternary block을 시험한다. (d=13\to7\to4)라는 두 단계 dyadic recursion의 첫 검증이므로, d11보다도 일반 귀납의 구조를 더 강하게 시험한다.

다섯째, weighted Gröbner 또는 Rees algebra로 half-turn family의 initial ideal을 계산해, root-budget strata와 cycle type 사이의 대응을 정리로 만든다. 여기서부터는 “수치적으로 잘 되는 split”이 아니라 “왜 그 split이 그 character를 갖는가”가 증명된다.

---

## 결론

지금 가장 강한 그림은 다음이다.

[
\boxed{
\text{Phase retrieval at }4d-5
\text{ is a character-killing problem in real Schubert calculus.}
}
]

짝수는 half-turn fixed stratum 자체를 degree contradiction으로 없앤다.

홀수는 fixed stratum이 더 작은 Wronski/Schubert 문제로 살아남는다.

split-line은 그 lower problem의 cycle type을 바꾸고, 우리가 해야 할 일은

[
\chi^{(n,n)}(\mu)=0
]

인 pattern을 고른 뒤 boundary strata를 재귀적으로 제거하는 것이다.

그래서 “비특수 홀수도 (4d-5)일 것 같다”는 분위기는 유지되지만, **모든 홀수에 defect-(1) 하나를 반복하면 된다는 형태는 아마 틀렸다.** (d=7)에는 transposition 하나가 맞았고, (d=11)에는 세 transposition, (d=13)에는 3-cycle block이 맞을 가능성이 높다.

이게 지금까지 숨어 있던 구조에 가장 가까운 답이다. 무작위 각도 탐색을 계속하는 대신, 이제는 **partition과 character를 먼저 설계하고 그다음 측정기하를 역설계해야 한다.**

[1]: https://arxiv.org/pdf/1312.0158 "https://arxiv.org/pdf/1312.0158"
[2]: https://math.mit.edu/~apost/papers/weightedCatalan.pdf "https://math.mit.edu/~apost/papers/weightedCatalan.pdf"
