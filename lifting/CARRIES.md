# The carry law for a paperfolding block

This is a companion to [the lift and its proofs](README.md). Here a carry can be negative because we first multiply the signed letters $+1,-1$ directly. Section 4 gives the conversion to ordinary $0,1$ digits.

## 1. Raw coefficients and carried coefficients

Fix $b=p$ prime. For a bounded integer word $a$ write $X=\sum_{i\ge1}a_{u+i} b^{-i}$. Express a positive multiplier prime to $b$ by $d=\sum_{i=0}^L q_i b^i$, $0\le q_i<b$, $q_0 q_L\ne0$. Polynomial multiplication before carries produces
$$
 U_j=\sum_{i=0}^L q_i a_{u+i+j},\qquad
 dX=P+\sum_{j\ge1}U_j b^{-j},\qquad P\in\mathbb Z.
$$
On the field side the negative coefficients of $(\sum q_i t^i)t^u F(t)$ are $U_j\bmod p$. To get first index $>m$, one needs all $m$ entries to vanish modulo $p$.

On the real side fix an integer center $c$, put $C_0=c-P$, and set $C_j=b C_{j-1}-U_j$. Telescoping gives
$$
 dX-c=b^{-m}\left(\sum_{\ell\ge1} U_{m+\ell}b^{-\ell}-C_m\right).
\tag{4}
$$
Thus the right relation is $U_j=b C_{j-1}-C_j$. Zero residual columns can have $U_j\ne0\bmod p$ whenever $C_j\ne0\bmod p$.

There is a useful bound with an exact interpretation. If $|a_i|\le H$, the infinite tail in parentheses before subtracting $C_m$ has magnitude $\le B=H\sum_i q_i/(b-1)\le H(L+1)$. An error $|dX-c|\le b^{-m}$ forces $|C_j|\le B+1$ up to $m$. Conversely a path of integer carries with $|C_j|\le B+1$ through $m$ gives $d\|dX\|\le d(2B+1)b^{-m}$. Just satisfying a formal recursion with unrestricted carries gives no bound.

For a finite algorithm, start with all integer $C_m$ in this range and work backwards using $C_{j-1}=(C_j+U_j)/b$, rejecting nonintegers. Equivalently check $C_m\equiv-\sum_{j=1}^m U_j b^{m-j}\pmod{b^m}$. When $b^m>2(B+1)$ there is at most one possible terminal carry. To certify a lower bound, excluding that path suffices at the chosen accuracy. To certify a small product one can bound the remaining tail in (4) by reading further digits. In a real counterexample with uniform lower bound $\eta$, every such path must satisfy $m\le\log_b(d(2B+1)/\eta)$. At a fixed digit length this leaves an $O(\log L)$ uncertainty from the elementary carry bound.

## 2. The exact gcd for the signed word

Take $b$ odd, $N=2^k$, $k\ge1$, $n=2N$, $z=b^N$ and $D=b^n-1$. Use any instruction sequence and choose a start $u=sN$ with high letters $A,-A,A$ as in [§3](README.md). Let $W$ be the signed value of the first length-$n$ block. Then
$$
\gcd(D,W)=(b^2-1)\begin{cases}N/2 & k\ \mathrm{even},\\ N & k\ \mathrm{odd}.\end{cases}
\tag{5}
$$
Indeed write $D=(b^2-1)\prod_{i<k}E_i$, $E_i=b^{2^{i+1}}+1$. The odd parts of the displayed factors are pairwise coprime, since each preceding factor divides the next one minus 2. By (3) of the main note every term is divisible by $b^2-1$, including $A(z-1)$.

For $i<k-1$, reduce (3) modulo any odd prime dividing $E_i$. Then $z=1$ in this residue field, the upper letters cancel and only the nonzero term from layer $i$ survives. For $i=k-1$, $z=-1$ and $y=b^{2^{k-1}}$ satisfies $y^2=-1$. The surviving layer is $\pm2y$ and the upper letters contribute $\pm2$, so cancellation would require $y=\pm1$, impossible at an odd prime. Thus there are no further odd factors.

Finally put $\sigma=v_2(b^2-1)-1$. The 2-adic valuation of $D$ is $k+\sigma+1$. All $k$ low terms and the one upper term in (3) have valuation $k+\sigma$. After dividing by this power of 2 their sum is odd for even $k$, even for odd $k$. This proves (5). With $p=b$ we can use (5) instead of $N$ in the real witnesses. For regular paperfolding the reduced score is asymptotic to $2/\gcd(D,W)^2$.

## 3. The carries have an exact binomial distribution

Use the simpler divisor $N$, so $d=D/N$ and $q_i$ are its digits, padded to $n$ places. Let $w_j$ be the periodic extension of the first block $a_{u+1},\ldots,a_{u+n}$. Use signed letters and the actual center $c=W/N$ for $dX$. For $i$ taken modulo $n$ let $r_i$ be the least positive residue of $b^{-i-1}\pmod N$. Since $b^n\equiv1\bmod N$,
$$
 q_i=(b r_i-r_{i-1})/N,\qquad
 C_j=\frac1N\sum_{i=0}^{n-1} r_i w_{j+1+i}.
\tag{6}
$$
The first identity is long division. Its digits lie in $[0,b-1]$ and summing with weights $b^i$ telescopes to $d$. The second sum is integral since $r_i\equiv b^{n-1-i}\bmod N$ and a rotation of $W$ is divisible by $N$. Substituting the first identity gives $b C_j-C_{j+1}=\sum_i q_i w_{j+1+i}$. These are precisely the carries at the periodic center, since a periodic bounded solution is unique by subtraction and (4). The actual word agrees with $w$ through $2n-1$ places. Thus the polynomial part $P$ and all $U_1,\ldots,U_n$ agree for the actual and periodic words, and the first $n$ carry steps are exact for the actual word as well.

Define $J=\max(0,k-\sigma-1)$. Take $j$ uniformly in $\{0,\ldots,n-1\}$. The following is an exact frequency statement over a deterministic block.
$$
\boxed{\quad C_j\ \stackrel{\mathrm{law}}{=}\ 2^\sigma (\xi_1+\cdots+\xi_J),\quad
  \xi_i\text{ independent and uniform on }\{-1,1\}.\quad}
\tag{7}
$$
In particular $2^\sigma(2v-J)$ occurs exactly $n\binom{J}{v}/2^J$ times. For $b=3$, $N=64$, the values $-12,-4,4,12$ occur $16,48,48,16$ times respectively. Every choice of the folding instructions gives the same histogram at the designated starts.

**Proof.** The upper pair at spacing $N$ cancels because $b^N\equiv1\bmod N$. At level $\ell<k$ the two opposite letters occupy two residue classes in $i$ modulo $T=2^{\ell+2}$, separated by $\Delta=T/2$. If $\sigma+\ell+1\ge k$ then $b^\Delta\equiv1\bmod N$ and their contributions cancel.

Otherwise put $a=\sigma+\ell+2\le k$. The values $r_i$ on one class modulo $T$ cover, with equal multiplicity, every residue modulo $N$ in a single class modulo $2^a$. This follows because $b^T-1$ has valuation $a$, and successive squarings show the order of $b^T\bmod N$ is $2^{k-a}$. This divides $n/T$. The opposite class shifts the representative modulo $2^a$ by $2^{a-1}$, since $v_2(b^\Delta-1)=a-1$ and all residues are odd. The two lists of least positive representatives therefore differ in mean by $\pm 2^{a-1}$. The contribution to (6) is
$$
 \pm\frac{n}{TN}\,2^{a-1}=\pm2^\sigma.
$$
Its sign depends only on $j\bmod T$ and flips on replacing $j$ by $j+\Delta$. In increasing order of $\ell$, each sign is determined by the lowest $\ell+2$ bits and is fair conditional on the lowest $\ell+1$ bits. All earlier signs are functions of those lower bits. This proves independence and (7). $\square$

**Consequence.** For fixed odd prime $p=b$ the fraction of nonzero $U_1,\ldots,U_n$ modulo $p$ tends to $1-1/p$. Indeed $U_{j+1}\equiv-C_{j+1}\bmod p$. For the sum in (7), any nonconstant Fourier coefficient modulo $p$ is a power $\cos(2\pi m/p)^J$ with absolute value tending to zero, where $m$ is nonzero modulo $p$. Multiplication by $2^\sigma$ permutes the residues. More concretely the deviation of the zero fraction from $1/p$ is at most $(1-1/p)\cos(\pi/p)^J$. The real witness has error of order $p^{-n}/N$, yet a positive proportion of its raw columns are nonzero in the field. This gives an explicit failure of a test based only on the ranks of coefficient matrices, even when one uses the canonical base-$p$ expansion of the multiplier.

## 4. Ordinary digits and a local test

For $w'_j=(1+w_j)/2$, formula (6) gives $C'_j=(S+C_j)/2$ where $S=N^{-1}\sum_i r_i$. Here the period integer becomes $(D/(b-1)+W)/2$. It is divisible by $N$ since $2N$ divides both $W$ and $D/(b-1)$ for $k\ge1$. This follows from (5) and the valuation of $D$. The same relation modulo $p$ therefore retains the limiting fraction $1-1/p$. For regular paperfolding at $p=3$, $N=64$ this changes the signed values above to $24,28,32,36$ since $S=60$. The residue sum and hence the translation should be computed from (6) for the chosen base.

For any cyclic block of length $n$ with $N\mid b^n-1$, one can test whether division by $N$ is compatible with the integer center by taking the weighted sum in (6) modulo $N$, without constructing the full integer $W$. For near-square blocks with deficit $s$ the test gains $N^2 b^{-s}$ in (1). In particular, in a search for a counterexample one should reject families with $2\log_b N-s$ unbounded. The successful paths in this paperfolding example carry information at every active dyadic level. A digit test that only allows zero or a fixed small set of signed carries can miss them.

## 5. A restriction on how simple the carries can be

There is a general necessary condition, even without a dyadic construction. Suppose the field word has first-index bound $j(t^s Q F)\le\deg Q+C$ for every nonzero polynomial and every shift. Let $R(t)=\sum_{i=0}^r R_i t^i$ be nonzero of degree $r$, and suppose
$$
 \sum_{i=0}^r R_i C_{a+j+i}=0\bmod p,\qquad 1\le j\le m-r,\qquad a\ge0 .
$$
Then
$$
 \boxed{\qquad m+1\le L+2r+C.\qquad}
$$
In fact $C_j\equiv-U_j\bmod p$ for $j\ge1$. Thus multiplying the original degree-$L$ digit polynomial by $R$ and increasing the shift by $a$ gives at least $m-r$ zero fractional coefficients. Apply the assumed bound at degree $L+r$. This also explains why it is dangerous to model all successful carries by a fixed small collection of linear recurrences. If $d\|dX\|$ tends to zero, taking $m=\lfloor-\log_p\|dX\|\rfloor$ makes $m-L$ unbounded, while (4) keeps the integer carries bounded in terms of $L$ on the tested window. Their necessary recurrence length modulo $p$ must diverge.

For the specific family (7), there is a stronger conclusion. Take $k\ge2\sigma+1$ and put $T=2^{J+1}=N/2^\sigma$. Over $\mathbb F_p$ the signed cyclic carry sequence has **least period** $T$. The highest active layer changes sign under a shift by $T/2$, while all lower ones are fixed. The change is $\pm2^{\sigma+1}$, nonzero modulo $p$. Since $T$ is a power of two and is a period, no proper divisor is a period. The same holds after the binary recoding.

A linear recurrence for this periodic sequence must have degree at least
$$
 \operatorname{ord}_{T}(p)=2^{k-2\sigma}=N/2^{2\sigma}.
$$
To see this, the minimal polynomial of the cyclic shift acting on the sequence divides $X^T-1$, which is squarefree since $p$ is odd. It has a primitive $T$-th root among its roots, for otherwise it divides $X^{T/2}-1$. The Frobenius orbit of that root has length $\operatorname{ord}_T(p)$. The order formula follows from $v_2(p^{2^j}-1)=\sigma+j$ for $j\ge1$ and $v_2(p-1)\le\sigma$. Even a recurrence only required on the $n$ consecutive observed terms obeys this lower bound. A smaller degree leaves at least a full period of equations, making it a recurrence for the entire periodic extension. Thus the ordering of the carries has linear complexity proportional to $N$ over the field even though their signed size is only $O_p(\log N)$ and their histogram is binomial.
