# A denominator bound for every pair of middle cuts

The [integer transfer bound](RELAY5.md#3-the-cost-of-mapping-the-old-lattice-into-the-new-one) compares the two lattices with equal weight on both coordinates. The matrices at actual continued-fraction cuts can have very different row sizes. Here is a bound that allows the two cuts to lie **anywhere** in the two windows.

## 1. Statement

Keep $B=2^b$, $Y=5^B$, $F=Y^4-1$, $E=Y^4+1$, $g=6B$, $L=146 F/g$ and the [earlier rotations](PARENT5.md#6-a-test-on-denominators-only). At $B$ use the cut $u\in[0,B]$ and $c=C_u$, $\delta=\gcd(c,L)$, $m=L/\delta$, $\omega=(c/\delta)^{-1}\bmod m$. At $2B$ use $v\in[0,2B]$ with primed notation. If $K_i$ is a continued-fraction prefix product for $\omega/m$, put
$$
 Z_i=\begin{pmatrix}\delta&0\\g\omega&-gm\end{pmatrix}K_i.
$$
Its columns form a basis of $\Lambda_{B,u}=\{(cq+Lp,gq):p,q\in\mathbb Z\}$. Use $Z'_j$ at $2B$. For indices satisfying the two middle-window bounds
$$
 \begin{aligned}
 Y^{2-u/(2B)}&\le\delta Q_i/146\le Y^{3-u/(2B)},\\
 Y^{4-v/(2B)}&\le\delta' Q'_j/146\le Y^{6-v/(2B)},
 \end{aligned}                                                       \tag{1}
$$
let $D$ be the least positive common denominator of the rational matrix $Z'_j W Z_i^{-1}$ for any nonzero integer matrix $W$. Then
$$
 \boxed{\quad D\|W\|_\infty\gg Y^\gamma,\qquad
 \gamma=\begin{cases}
       11/16&u=B/2,\ v=B,\\
       1/4&0\le u\le B,\ v=B,\\
       1/8&0\le u\le B,\ 0\le v\le2B .
       \end{cases}\quad}                                             \tag{2}
$$
Use the strongest applicable line. The norm is maximum absolute entry. In particular the change between the two actual bases ($W=I$) has a large denominator. This denominator divides $146 F$ and is prime to 5. The change is an invertible matrix modulo every $5^k$, with determinant $\pm E$. There is no contradiction between that invertibility and (2).

**Scope.** The estimate rules out a change given by a rational matrix with both small common denominator and small reindexing $W$. It does not rule out useful relations solely over $\mathbb Z/5^k$, special transfers of just one column, or transfers with large denominators.

## 2. The weights

Write $a=\log_Y(\delta Q_i/146)$ and $d=\log_Y(\delta' Q'_j/146)$. Then
$$
 \operatorname{diag}(Y^{-a},Y^{a-4})Z_i,\qquad
 \operatorname{diag}(Y^{-d},Y^{d-8})Z'_j
$$
and their inverses have uniformly bounded entries. Indeed the two denominator entries are ordered and each of the two absolute errors $|\omega Q-m P|$ is at most $m/Q_i$ by the convergent inequalities. The first normalized determinant has magnitude $146 F/Y^4$ and the second $146FE/Y^8$.

For $s=d-a$, $t=d+a-4$ and
$$
     e=(s,t,4-t,4-s)
$$
in row order, define $\mathcal H(M)=\max_\nu |M_\nu|Y^{-e_\nu}$. With $M=DZ'_j W Z_i^{-1}$ we have $\mathcal H(M)\ll D\|W\|_\infty$ and $M\Lambda_{B,u}\subseteq\Lambda_{2B,v}$. We prove $\mathcal H(M)\gg Y^\gamma$ for every nonzero integer matrix with that inclusion.

## 3. The polynomial tests

Take $n=2^r$ and $T=5^{B/n}$. First suppose $u=B/2$ and $v=B$. Use the polynomials $N_l,H_l$ of [CONTINUANT5 (1)](CONTINUANT5.md#1-the-inverse-on-each-factor). Stack the entries of $M$ in row order. The two rows at the new factor $E=T^{4n}+1$ are
$$
 (N_1,0,-H_1,0),\qquad(0,N_1,0,-H_1),
                     \qquad z=T^n.
$$
At each old factor $l=1,\ldots,r$ take
$$
 (N_{l+1}H_l,N_{l+1}N_l,-H_{l+1}H_l,-H_{l+1}N_l),
                \qquad z=T^{n/2^l},\quad E_l^*=z^4+1 .
$$
Here each entry is evaluated at the indicated $z$. At these integers the rows annihilate $M$ modulo the corresponding odd halves. This is [the row argument in RELAY5 §3](RELAY5.md#3-the-cost-of-mapping-the-old-lattice-into-the-new-one) before first factoring out $P$. At the new factor $\Lambda_{B,u}$ surjects modulo $E/2$ because its index $146F$ is coprime to $E/2$.

For varying rotations take $n=4$. Round $n(u-B/2)/B$ and $n(v-B)/B$ to $h,h'$ respectively. Multiply the second **input** column's coefficients (entries 2 and 4) at the old factors by $T^h$. Multiply the first **output** row's coefficients (entries 1 and 2) at all factors by $T^{h'}$. Negative powers are valid modulo the indicated polynomials. For
$$
   w=u-B/2-hB/n,\qquad w'=v-B-h'B/n
$$
the system with these polynomial coefficients annihilates the entries of
$$
 M^*=\operatorname{diag}(5^{\max(w',0)},5^{\max(-w',0)})\ M\
               \operatorname{diag}(5^{\max(-w,0)},5^{\max(w,0)}).
$$
Indeed changing $u$ multiplies the second coordinate of the input line $(H_l,N_l)$ by $5^{u-B/2}$. Changing $v$ multiplies the first coefficient of the output line equation by $5^{v-B}$. At the new factor a separate scaling of each column preserves the two zero congruences. In particular
$$
 \mathcal H(M^*)\le 5^{|w|+|w'|}\mathcal H(M),\qquad
 |w|,|w'|\le B/8 .
$$
For the fixed cuts take $M^*=M$ and both rotations zero.

## 4. From finitely many ranks to an integer bound

Treat $T$ as an indeterminate. Let $\Phi$ be the $\mathbb Q[T]$-linear map given by the displayed rows, reduced in their respective polynomial quotients. Its target has dimension $12n-4$ over $\mathbb Q$. It is onto by coprimality of the factors over $\mathbb Q$, the two independent rows at $E$, and a nonzero row at each $E_l^*$. The factors are cyclotomic polynomials of 2-power order. In particular the factors $N_l$ used as pivots are units in the relevant fields.

Put $i=\lfloor ns+1/2\rfloor$, $j=\lfloor nt+1/2\rfloor$ and let
$$
 d_\nu=\max(0,x_\nu+c+1),\qquad
 (x_1,x_2,x_3,x_4)=(i,j,4n-j,4n-i).
$$
Here $c$ is a small auxiliary integer, unrelated to the rotated numerator of §1. The [finite calculation](cuts5.py) checks that
$$
 \big\{\Phi(T^a e_\nu^{\rm std}):\ 1\le\nu\le4,\ 0\le a<d_\nu\big\}
                                                               \tag{3}
$$
is linearly independent, where $e_\nu^{\rm std}$ are coordinate columns. Ranks are computed modulo the prime 1009, so a full column rank proves the same result over $\mathbb Q$.

| Cuts | $n$ | $c$ | Rounded size pairs | Rounded rotations | Bound for $\mathcal H(M^*)$ |
|---|---:|---:|---:|---:|---:|
| Both fixed | 8 | 5 | 297 | 1 | $\gg Y^{11/16}$ |
| First varies, second fixed | 4 | 1 | 123 | 5 | $\gg Y^{3/8}$ |
| Both vary | 4 | 1 | 175 | 45 | $\gg Y^{3/8}$ |

The last test includes the second as a subset. In the fixed case the grid is
$$
 3n/4\le i\le15n/4,\quad 5n/4\le j\le17n/4,\quad
 -n/2\le j-i\le3n/2,\quad 3n-1\le i+j\le7n+1.
$$
In the variable case use
$$
 0\le i\le9n/2,\quad n/2\le j\le5n,\quad
 -n\le j-i\le2n,\quad 2n-1\le i+j\le8n+1,
$$
with $-2\le h\le2$, $-4\le h'\le4$. These follow from (1) using $t-s=2a-4$, $t+s=2d-4$. The difference bounds have integer endpoints after multiplying by $n$, so the same rounding in both variables preserves them.

**Why this suffices despite integer carries.** Enlarge the four degree bounds $d_\nu$ to $f_\nu$ one at a time until (3) is a basis. If none of the four next columns increases the span, the span contains the images of all four constant columns and is closed under multiplication by $T$. Surjectivity then shows it is already the entire target.

Express each next column in this basis and subtract that expansion. The resulting relations are columns of a polynomial matrix $S$ whose row $\nu$ has leading term $T^{f_\nu}$ in position $\nu$ and strictly lower degrees everywhere else. Each column is in the kernel of $\Phi$. Hence
$$
                  \det S= E^2 \prod_{l=1}^r E_l^* .                \tag{4}
$$
Indeed $E$ occurs at least twice because the rank drops by two there. Each remaining factor divides the determinant. Both sides are monic of degree $\sum f_\nu=12n-4$.

Return to the integer $T=5^{B/n}$, and let $z$ stack the four entries of $M^*$. Every column of $S(T)$ after clearing fixed denominators, and $z$ itself, satisfies the same row congruences modulo the odd halves. A determinant with any column replaced by $z$ thus has the full product of odd halves in (4), with the new one counted **twice**. For the latter assertion, the two independent row equations can be put in two separate rows by invertible row operations modulo $E/2$, since $N_1$ is a unit there. Lifting those operations to integer representatives gives two rows divisible by $E/2$ and a change determinant coprime to $E/2$. At the old factors the $N_{l+1}N_l$ entry times a power of $T$ is a unit. The odd halves are pairwise coprime.

By Cramer's rule the denominators of $S(T)^{-1}z$ are therefore bounded by a fixed constant including the fixed powers of 2. The vector is nonzero. On the other hand $\operatorname{diag}(T^{-f_\nu})S(T)$ tends to the identity. This forces $\max_\nu |z_\nu|/T^{f_\nu}\gg1$. Since $f_\nu\ge d_\nu\ge n e_\nu+c+1/2$, we obtain
$$
                   \mathcal H(M^*)\gg Y^{(c+1/2)/n}.
$$
All systems used are finite in number. The constants can be taken simultaneously over the grid. Subtracting the exponent cost for each varying rotation proves (2).

Run `python -B lifting/cuts5.py` for the [rank and arithmetic log](cuts5.txt). In addition to the rank tests it checks the actual row congruences on six cut pairs at each of five small scales.
