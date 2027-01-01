# What transfers on doubling

Keep $B=2^b$, $T=5^{B/8}$, $X=T^4$, $Y=T^8$, $F=Y^4-1$, $E=Y^4+1$, $g=6B$, $L=146F/g$, $c=C_{B/2}$. The reduced reverse rational is $G_B=\omega/m$, $m=L/\delta$. A prime denotes the doubled scale, so $L'=73FE/g$, $G_{2B}=\omega'/m'$. We use the [polynomials of each factor](CONTINUANT5.md#1-the-inverse-on-each-factor) and the [fixed half-shift](DOUBLING5.md). All bounds concern the ordinary $0,2,3$ lift.

## 1. Why the endpoint hits do not transfer

**Claim.** If $Q\ne0$, $\ell Q=aL+\beta c$, $\ell>0$ and $\ell,1+|a|,1+|\beta|=5^{o(B)}$ are integers, then
$$
 |Q|\,\|QG_{2B}\|\ \ge\
 \begin{cases}
      5^{27B/8-o(B)} &\beta\ne0,\\
      5^{3B-o(B)}    &\beta=0.
 \end{cases}                                                      \tag{1}
$$
This includes $Q=v$ and $Q=m$, the last two denominators at $B$, in that order. It also holds for any fixed $\epsilon>0$ with $|a|,|\beta|\le T^{1-\epsilon}$ and $\ell=5^{o(B)}$. Thus (1) excludes reuse of a whole terminal segment, including denominators for which the reversed suffix denominator in [DOUBLING5 (8)](DOUBLING5.md#4-what-the-middle-product-has-to-do) is at most $T^{1-\epsilon}$. For a continued-fraction convergent the product would be less than 1.

**Proof of the height estimate.** For $\beta\ne0$ put $R=aL+\beta c$, $r=g\beta$ and $d=(EXR-(50E-V_2(Y))r)/146$. These give [the original lattice](PARENT5.md#3-exactly-when-this-gives-a-real-backward-gain) at $u=B/2$ with signed integers. Since $0<|r|<EF$, one has $d\ne0$. Apply [FINITE5 (2)](FINITE5.md) after a possible sign change. This gives
$$
 e^{-O(\sqrt B)}\le\left|\frac{dr}{XEF}\right|
 \le\frac{|\beta R|}{L}+\frac{|50E-V_2(Y)|r^2}{146XEF}.
$$
The second term decays exponentially in $B$ in the stated range. Thus $|Q|\ge T^{32-o(1)}/(\ell|\beta|)$. For $\beta=0$ use $|Q|=|a|L/\ell$.

**Two residue calculations.** Write
$$
 O=T^4-1,\qquad U=1+T^4+\cdots+T^{28},\qquad F=OU .
$$
We use polynomial identities over $\mathbb Q$. Below $x\doteq y\bmod M$ means that after multiplication by a positive integer of size $O(B^s)$ for some fixed $s$, the difference is an integer multiple of $M$. This convention allows fixed rational denominators and factors of $g$. Products by arbitrary integers and by rationals of polynomially bounded denominator preserve it. For coprime odd parts of a fixed number of moduli with bounded powers of 2, we can combine these statements by multiplying the clearing factors and a bounded power of 2.

There are fixed polynomials $C_*,D_*$ of degree below 28 with
$$
       c/g\doteq C_*(T),\qquad c'/g\doteq D_*(T)\pmod U .
$$
Indeed $U=\prod_{j=1}^3 (z_j^4+1)$, $z_j=T^{2^{3-j}}$. On the $j$th factor take $C_*=H_j(z_j)/N_j(z_j)$ and $D_*=2H_{j+1}(z_j)/N_{j+1}(z_j)$ in its polynomial quotient ring, using [CONTINUANT5 (1)–(3)](CONTINUANT5.md#1-the-inverse-on-each-factor). All these polynomials are units there. To pass from the rational polynomial ring to integer congruences one clears the fixed denominators of the Bézout identities. The other new factor has
$$
 c'/g\doteq J(Y)\pmod E,\qquad
           J(Y)=\frac{-1022+6049Y+1752Y^2-14919Y^3}{193} .
$$
This is $2H_1(Y)/N_1(Y)$ modulo $Y^4+1$. Write $c/g=C_*(T)+tU$, where the rational $t$ has polynomially bounded denominator and $|t|\ll T^4$.

Choose $P$ nearest to $QG_{2B}$, $e=\omega' Q-m'P$. Then $c'e\equiv\delta' Q\bmod L'$. Let $\operatorname{rem}_M$ mean polynomial remainder modulo $M$. Define
$$
 \begin{aligned}
 S&=\operatorname{rem}_U(C_*D_*^{-1}),\quad K=\operatorname{rem}_E(J^{-1}),\\
 V&=UK,\quad A=OV,\quad
 W=S+U\operatorname{rem}_E\!\left(O(S-K C_*)/2\right).
 \end{aligned}
$$
In these expressions $J$ is evaluated at $Y=T^8$. Direct reduction gives
$$
 \boxed{\quad
 \ell e\doteq\delta'\!\left[
          \beta(W+t V)+\frac{146a}{g^2} A
                   \right]\pmod{UE}.\quad}                         \tag{2}
$$
Indeed at $U$ the right side is $\delta'\beta S$. At $E$ use $OU=-2$, $JW=C_*$, $JV=U$, $JA=-2$ and $L=-292/g$ modulo this factor. These are exactly the two reductions of $\ell c'e=\delta'(aL+\beta c)\bmod L'$. All inverses here are computed in the polynomial quotient rings before clearing denominators.

The [polynomial check](relay5.py) gives
$$
 \deg W=59,\quad [T^{59}]W=\frac{377914689285965905463067}{461723933186308538686442354},
 \qquad
 \deg V=52,\quad\deg A=56,\quad [T^{56}]A=-\frac{21739835}{4630883122}.
$$
The weaker degree-23 obstruction in [the same log](relay5.txt) is the nonzero leading coefficient of $\operatorname{rem}_J(\operatorname{rem}_E(O(JS-C_*)))$. Only the displayed degrees and nonvanishing for $W,V,A$ are needed here.

Now $UE\asymp T^{60}$, $\delta'=T^{o(1)}$ by CONTINUANT5, and the right side of (2) is $O(T^{60-\epsilon+o(1)})$. Even after clearing all the denominators it is smaller than half the modulus for sufficiently large $B$. Therefore $|\ell e|$ is at least its absolute value. If $\beta\ne0$, the degree-59 term dominates both $tV$ and $aA/(g^2\beta)$, giving $|\ell e|\gg\delta'|\beta|T^{59}$. If $\beta=0$ we get $|\ell e|\gg\delta'|a|T^{56}/g^2$. Combine the height estimate with $\|QG_{2B}\|=|e|/m'$ and $m'\ll T^{64}$ to obtain (1).

## 2. Removing the new factor

It is useful to work in physical coordinates
$$
 \Lambda_B=\{(x,y)=(cq+Lh,gq):q,h\in\mathbb Z\},\qquad
 \operatorname{covol}(\Lambda_B)=146 F.
$$
If $(Q,P)^t$ is a convergent column at $2B$, its physical column is
$$
 (x,y)^t=(\delta' Q,\,2g(\omega' Q-m'P))^t .
$$
In fact this map takes $\mathbb Z^2$ bijectively onto $\Lambda_{2B}$, by the inverse congruence and the determinant $-146FE$. In particular consecutive columns are a basis, with determinant prime to 5.

On $E/2$ every column in $\Lambda_{2B}$ satisfies $2x\equiv J(Y)y$, by the factor $j=1$ at the new scale. The denominators in $J$ are units there. Solving this relation by polynomial columns of degree at most two gives
$$
 P(Y)=
 \begin{pmatrix}
 381323-8030Y+161165Y^2 & -83731+671417Y-12045Y^2\\
 1168+9946Y & 6049+14919Y^2
 \end{pmatrix},\qquad
 \det P=2404420635 E .
$$
Each column satisfies the relation identically modulo $Y^4+1$. At 5 the reduction is $\left(\begin{smallmatrix}3&4\\3&4\end{smallmatrix}\right)$, with both columns on the line $x=y$. A primitive hit has $x=0$ and $y\ne0$ modulo 5, so this image misses every such hit. There is exactly one factor 5 in the determinant. Replace the first column by the sum of the first and three times the second, divided by 5. For the resulting matrix $\widehat P$ the values are integral and
$$
 \det\widehat P=\kappa E,\quad \kappa=480884127,\qquad
 \widehat P\equiv
 \begin{pmatrix}26026&-83731\\3863&6049\end{pmatrix}
                       \pmod{5^k}\quad(1\le k<B).                 \tag{3}
$$

For any column set
$$
 \binom{a}{d}=\frac2E\operatorname{adj}(\widehat P)\binom{x}{y},
 \qquad
 \widehat P\binom{a}{d}=2\kappa\binom{x}{y}.
$$
The first vector is integral since $\widehat P$ and $(x,y)^t$ lie columnwise on the same line modulo $E/2$. These new columns form a basis of a lattice of covolume $4\kappa\cdot146 F$ when starting with consecutive convergents. In particular at $x\asymp Y^4$, one has $|y|\ll Y^4$ by the convergent bound, so $|a|,|d|\ll Y^2$. This is the balanced part of the doubled middle. For all the cuts (3) gives the exact row test
$$
 \boxed{\quad 5^k\mid Q\quad\Longleftrightarrow\quad
                26026 a-83731 d\equiv0\bmod5^k,\quad k<B.\quad}   \tag{4}
$$
At a hit $d$ is a unit since the two columns have unit determinant at 5. The same operation applies to the entire two-column continuant after converting to physical coordinates. Its action over $\mathbb Z_5$ is invertible. The new input lattice is essential. Iterating the constant matrix on a fixed starting column would require a further identification across scales.

## 3. The cost of mapping the old lattice into the new one

**Claim.** For any nonzero $2\times2$ integer matrix $M$ with $M\Lambda_B\subseteq\Lambda_{2B}$,
$$
                  \|M\|_\infty\gg_r Y^{\,3-2^{-r}}
                      \qquad(1\le r\le80) ,                      \tag{5}
$$
for each fixed $r$ and sufficiently large dyadic $B$. Here the norm is the largest absolute entry. The assertion for $r=1$ already gives $Y^{5/2}$. The [weighted version](CUTS5.md) handles any pair of actual middle bases and varying cuts. The upper range 80 is a finite rank certificate. No uniform constant as $r$ varies is claimed.

For comparison, pigeonholing gives a nonzero map of size $O(\sqrt{g}\,Y^3)$. Record the images of $(L,0)$ and $(c,g)$ modulo $\Lambda_{2B}$. The second has at most $146FE$ possible classes. The first is a multiple of $L$ in each coordinate. Multiplying it by $2g$ gives a class represented on the first coordinate axis by a multiple of $L$, hence at most $L'/L=E/2$ choices. The kernel of multiplication by $2g$ on a quotient of $\mathbb Z^2$ by a full-rank lattice has size at most $(2g)^2$ by Smith normal form. Thus there are $O(g^2 Y^{12})$ pairs of classes. Taking differences of two matrices in a box gives the assertion. No nonsingularity of this map is asserted.

**First step.** The lattice $\Lambda_B$ contains $146 F\mathbb Z^2$, and $\gcd(146 F,E/2)=1$. Hence the two columns of $M$ must each lie on the line $2x=J(Y)y$ modulo $E/2$. Therefore
$$
       H=\frac2E\operatorname{adj}(P) M\in\mathbb Z^{2\times2},
       \qquad P H=2\cdot2404420635 M,\qquad
       \|H\|_\infty\ll Y^{-2}\|M\|_\infty.
$$
Stack the entries of $H$ by rows into a column $h$ of length 4. For the old factor $j=b-i$ take $z=y_i$. In the polynomial ring modulo $z^4+1$ put
$$
 (p_j,q_j)=(N_{j+1},-H_{j+1})P(Y_j),\qquad
 \rho_j=(p_j H_j,p_j N_j,q_j H_j,q_j N_j).
$$
Here $H_j,N_j,Y_j$ are the polynomials of [CONTINUANT5 (1)](CONTINUANT5.md#1-the-inverse-on-each-factor). Reducing $M(c,g)^t$ at the factor yields
$$
                   \rho_j(z)h\equiv0\bmod (z^4+1)/2 .            \tag{6}
$$
Indeed $(c,g)$ is proportional to $(H_j,N_j)$ there with unit multiplier, and the image satisfies the next row equation. We only multiply by the scalar in $PH$, never divide by it modulo this factor.

At $j=1$ the matrix of the four coefficients of $\rho_1$ in ascending powers of $z=X$ is
$$
             \begin{pmatrix}4&1&2&3\\0&3&4&3\\0&0&1&4\\4&4&2&4\end{pmatrix}\bmod5 .
$$
Its determinant is nonzero. Thus (6) evaluates a nonzero cubic or lower polynomial with integer coefficients $O(\|h\|_\infty)$. If $\|h\|_\infty$ were smaller than a sufficiently small constant times $X$, then the value would be nonzero by leading-term dominance and smaller in absolute value than $(X^4+1)/2$. This proves (5) for $r=1$.

There is a version allowing an arbitrary earlier rotation while retaining the half-shift at $2B$. Replace $c$ in $\Lambda_B$ by $C_u$ from [PARENT5 (1)](PARENT5.md#2-one-rotation-and-one-euclidean-remainder). Write $u=tB/2+v$ with $|v|\le B/4$. In (6) at $j=1$ replace $N_1$ in the input pair by $5^v z^{t-1}N_1$. The four determinants for $t=1,2,3,4$ modulo 97 are $31,33,88,81$ respectively, and $z^4=-1$ only changes signs of two columns. Clear a negative exponent of 5 first. The same dominance argument gives $\|M\|_\infty\gg Y^2 X/5^{|v|}\ge Y^{9/4}$ uniformly in $u$.

**Further factors.** To verify (5) for fixed $r$, set $t=5^{B/2^r}$ and $d=2^r-1$. The $r$ moduli in (6) are the odd halves of
$$
  t^{4\cdot2^{r-j}}+1,\quad 1\le j\le r,\qquad
  U_r(t)=\prod_{j=1}^r(t^{4\cdot2^{r-j}}+1)=\frac{t^{4\cdot2^r}-1}{t^4-1}.
$$
We construct a rational polynomial matrix $S_r(t)$ of size 4, degree $d$, determinant $U_r(t)$, satisfying the $r$ row equations as polynomial congruences with $z=t^{2^{r-j}}$.

Start with $S_0=I$. At step $j$, in $\mathbb Q[z]/(z^4+1)$ form the row $\rho_j(z)S_{j-1}(z^2)$. Let $C_j$ be the matrix of its four columns in the basis $1,z,z^2,z^3$. If $C_j$ is invertible, with $Z$ the matrix of multiplication by $z$ in that basis, define
$$
       L_j=C_j^{-1}Z C_j,\qquad S_j(t)=S_{j-1}(t^2)(tI-L_j).
$$
The new factor kills the new row, has determinant $t^4+1$, and preserves all earlier equations. This proves the stated degree and determinant by induction. Only $S_{j-1}(1),S_{j-1}(-1),S_{j-1}(i)$ with $i^2=-1$ are needed to continue, since $z^2$ is a formal square root of $-1$. All 80 determinants in the recursion are nonzero modulo 97 by [the rank check](relay5.txt). This proves invertibility over $\mathbb Q$ at these steps without constructing polynomials of degree $2^{80}-1$.

At any one of the $r$ factors the polynomial matrix $S_r$ has rank three in the corresponding quotient field, since its determinant has that irreducible factor exactly once. Every row of its adjugate is therefore a multiple of the corresponding nonzero row from (6) there. Clearing fixed denominators in those polynomial identities and using the pairwise coprime odd halves, some fixed positive integer $A_r$ gives
$$
          A_r\operatorname{adj}(S_r(t))h
                          \ \in\ U_r(t)\mathbb Z^4.
$$
The factor $2^r$ needed for the even parts can be included in $A_r$. Since $h\ne0$ the left side is nonzero. Its height is $O_r(t^{3d}\|h\|_\infty)$ whereas $U_r(t)\asymp_r t^{4d}$. Thus $\|h\|_\infty\gg_r t^d=Y^{1-2^{-r}}$, as required.

**Scope.** A pair of consecutive physical convergents is a lattice basis. Thus the obstruction also applies to an integer transfer of both such columns. Passing to a rational transfer with small common denominator simply costs that denominator in (5). The estimate does not prevent one varying column from hitting the target in (4), and it says nothing against a matrix congruence that has no such small integer realization.

## 4. How far a fractional-linear correction can align the reversed tails

The discrepancy [DOUBLING5 (5)](DOUBLING5.md#2-exact-rotation-of-the-inverse-layers) persists under a wider class of changes of coordinates. Let $f(x)=(a x+d)/(s x+t)$ have integer coefficients of height $H\le T^{1/6-\epsilon}$, nonzero determinant and be defined at $\chi_b$. For each fixed $\epsilon>0$ and all large $b$,
$$
 \left| f(\chi_b)-\chi_{b+1}\right| \gg B^2/T .                  \tag{7}
$$
The same holds with $\tau$ in place of $\chi$, by conjugating with the two possible reflections. The phase translation attains this order of error. A shared continued-fraction convergent after such a correction therefore still has denominator $O(5^{B/16}/B)$.

**A quantitative quadratic test.** We give the details to avoid assuming that an irrational real limit is nonquadratic. For nonzero $P\in\mathbb Z[z]$ of degree at most two and height $H$,
$$
                        |P(\mathcal B)|\gg H^{-5}.               \tag{8}
$$
Write $\mathcal B=G_0 f_0(1/5)$, where
$$
 f_0(x)=\sum_{i\ge0}4^i
 \frac{50x^{2^i}+125x^{2\cdot2^i}-8x^{3\cdot2^i}-20x^{4\cdot2^i}}
 {1+x^{4\cdot2^i}} .
$$
Use $n=64$. The coefficient matrix at degrees $0,\ldots,3n-1$ of the columns $x^j f_0(x)^i$, first by $i=0,1,2$ then by $0\le j<n$, has determinant 3 modulo 5 by [the integer check](relay5.txt). This check uses only the first $3n$ coefficients. The first $n$ columns are the initial coordinate vectors, leaving a $2n$ square matrix.

It follows that there is a rational polynomial matrix $A(x)=x^n I+\text{terms of degree below }n$ with $A(x)(1,f_0,f_0^2)^t=O(x^{3n})$. Solve independently for the lower coefficients in each row. Adding the other columns times $f_0,f_0^2$ to column one shows $\det A(x)=O(x^{3n})$. Its leading coefficient is 1, so $\det A=x^{3n}$ exactly.

Choose a dyadic $N$ and write $z=5^N$, $D=z^4-1$. The first $\log_2 N$ denominators divide $D$, whence
$$
               \mathcal B=S/D+G_0 N^2 f_0(1/z),\qquad S\in\mathbb Z,\quad S=O(D).
$$
Let $R$ be the integer coefficient row of $D^2 P(S/D+G_0 N^2 x)$. It is nonzero of height $O(H z^8 N^4)$. Multiply $z^n A(1/z)$ by a fixed common denominator. Its rows are independent integral vectors of height $O(z^n)$ with evaluations $O(z^{-2n})$ at $(1,f_0(1/z),f_0(1/z)^2)^t$. Take two forming a nonzero determinant with $R$. Expanding after the same column operation gives
$$
  1\ll z^{2n+8}|P(\mathcal B)|+ H N^4 z^{8-n}.
$$
For large $H$ take $N$ least dyadic with $z^{55}\ge H$. The second term tends to zero and $z\le H^{2/55}$. Since $2(2n+8)/55<5$, this proves (8). For any fixed bounded $H$ take $N$ sufficiently large first to exclude zero, then use finiteness.

**Application.** Put $\ell_b=(M_b^*-\mathcal B)/C$ and $\Delta=(M_{b+1}^*-M_b^*)/C$. Unless $f$ is identically the translation $x\mapsto x+\Delta$, the expression
$$
           (s\ell_b+t)(\ell_b+\Delta)-(a\ell_b+d)
$$
is a nonzero polynomial in $\mathcal B$ of degree at most two with coefficients of height $O(H)$ after clearing fixed denominators. Its absolute value is $\gg H^{-5}$. Replacing the two limiting arguments by $\chi_b,\chi_{b+1}$ costs $O(H B^2/T)=o(H^{-5})$. Dividing by $|s\chi_b+t|\le2H$ proves a bound $\gg H^{-6}$, stronger than (7) in this range. The translation itself gives (7) by the nonzero leading term of DOUBLING5 (5).
