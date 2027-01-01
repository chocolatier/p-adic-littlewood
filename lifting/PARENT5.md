# Detecting a backward gain before the large quotient

Here $x$ is the ordinary base-5 Lai–Sprang lift from [WITNESS5](WITNESS5.md). The [three pulses](PULSES5.md) are available to every unit multiplier in the specified window. They do not choose the multiplier. The useful discriminator is a Euclidean remainder of a **slightly shifted reduced fraction**. The test below takes just the dyadic scale $B$ and an earlier cut $4B-u$ as inputs.

## 1. What the two hits have in common

The following indices count $0/1$ as convergent zero. The earlier convergent is computed before choosing $t$, the final depth. For both examples exactly one earlier convergent has the largest match.

| $B$ | Earlier shift $4B-u$ | $u$ | Earlier index | Next digit | Gain $h$ | $t=u+h$ | Final index in $J_t/M_t$ | Final next digit |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | 131 | $-3$ | 87 | 1 | 10 | 7 | 79 | 21,696,637 |
| 131,072 | 455,245 | 69,043 | 281,396 | 8 | 16 | 69,059 | 281,112 | 1,244,398,355,341 |

Both the earlier reduced fraction and its corrected version below give **the same** earlier convergent in each row. The ordinary real multiplier $d$ comes from a separate inversion. Its real inverse product has floor 21,696,637 or 1,244,398,355,342, respectively. The last value differs from the partial quotient by one.

The shifts in this table come from tracing known witnesses forward until the real product belongs to $[1/10,1/2)$. Recovering them from those cuts is a retrospective test. [Section 5](#5-fixed-cuts-without-a-known-final-witness) uses fixed cuts independent of the hits.

## 2. One rotation and one Euclidean remainder

Write $Y=5^B$, $E=Y^4+1$, $F=Y^4-1$, $D=EF$, $g=6B$, $V=-5Y^3-37Y^2-11Y-23$ as in [DESCENT5](DESCENT5.md). Let $B\ge4$ be a power of 2. Construct $J_2/M_2$ once by [the smaller-block formula (4)](DESCENT5.md#3-the-smaller-rational-and-exact-reconstruction). Set
$$
 L=M_2=\frac{146F}{g},\qquad U=25J_2\bmod L,\qquad
 C_u=5^{-u}(U+50g)\bmod L,\qquad \Omega_u=C_u/L.                 \tag{1}
$$
Take least nonnegative residues. The inverse of 5 exists modulo $L$. For $u<0$ use ordinary multiplication by $5^{-u}$. Each increase of $u$ by one gives another rotation of the same periodic base-5 expansion. In particular $5C_{u+1}=C_u+bL$ for a unique digit $b$.

Define
$$
 \rho_u=\Omega_u-\frac{50g}{5^uL}.
$$
We allow integer translates of $\rho_u$, translating convergent numerators accordingly. In the table no translation is necessary. For $2\le u\le B$ its fractional part is precisely $J_u/M_u$. Indeed $M_u=5^{u-2}L$ and
$$
     25J_u\equiv U\bmod L,\qquad J_u\equiv-2g\bmod5^{u-2}
$$
by the three congruences in DESCENT5. The representative $(5^u C_u-50g)/25$ satisfies both. For $u<2$ we get $\{\rho_u\}=\{5^{2-u}J_2/M_2\}$. Thus $u=-3$ for the first hit means a forward shift by five places from the natural depth-two fraction.

For a reduced $p/q$ with $q>0$ put
$$
 R=C_u q-Lp,\qquad h=v_5(R).                                     \tag{2}
$$
A positive match forces $5\nmid q$. The interesting case here is $R\ne0$ and $2\le u+h<B$. For $j\ge0$ take $b_j=(5^j C_{u+j}-C_u)/L$, an integer in $[0,5^j)$. Then
$$
 \begin{aligned}
 b_j &\equiv -C_u/L\pmod{5^j},\\
 5^j\mid R
 &\iff 5^j\mid p+b_jq,\\
 p_j&=(p+b_jq)/5^j,\qquad
 q\rho_{u+j}-p_j=5^{-j}(q\rho_u-p) .                            \tag{3}
 \end{aligned}
$$
The last equality as a change of integral center holds through $j=h$. It fails to give an integer center at $h+1$. The same equation holds with $\Omega$ in place of $\rho$. **The match divides the error by exactly 5 each time and keeps the same denominator.**

For a direct test on the ordinary reduced CF of $\rho_u$, start with $R_{-1}=-L$, $R_0=C_u$ and update by $R_{i+1}=a_{i+1}R_i+R_{i-1}$ using its digits. Only residues modulo powers of 5 are needed. On the corrected CF of $\Omega_u$ these are already the signed Euclidean remainders. The corrected rational has denominator $L$ before cancellation at every cut.

| $B$ | Matched low digits of $-C_u/L$ and $-p/q$ in base 5 | Next unmatched digits | Best and second depths on $\rho_u$ | Best and second on $\Omega_u$ |
|---:|:---|:---|:---|:---|
| 32 | `0040231103` | 4 and 0 | 10 and 3 | 10 and 3 |
| 131,072 | `4023412113204132` | 0 and 1 | 16 and 8 | 16 and 9 |

Digits are written with the units digit last. These are residues of the reduced fraction. They are not the preceding base-5 digits of $x$.

**A reverse-CF interpretation.** If $\Omega_u=[0;a_1,\ldots,a_n]$ with last digit greater than one and $\delta=\gcd(C_u,L)$, the denominator of $[0;a_n,\ldots,a_{i+2}]$ is $|R_i|/\delta$. This follows by running the Euclidean recurrence backward from remainders $0,\delta$ and using invariance of the continuant under reversal. A final 1 in a reversed word may be retained. Since $5\nmid\delta$, the match is the valuation of that denominator. In the two examples the reversed indices are 92 and 429,942 and the respective valuations are 10 and 16. The intervening next digits are still only 1 and 8.

### How the large digit grows

For a convergent $p/q$ to $\rho_u$ with $q>1$, write $a$ for its next quotient, $\lambda=q_{\rm prev}/q$ for its left continued-fraction tail, and $\xi$ for the fractional part of its right complete quotient. Thus $1/(q|q\rho_u-p|)=a+\lambda+\xi$. In the examples $q|q\rho_u-p|<1/2$, so (3) gives convergents at each step by the continued-fraction criterion. The preceding denominator $v$ is specified by $0<v<q$ and $pv\equiv-\operatorname{sgn}(q\rho_u-p)\bmod q$. Hence its new value is $5^jv\bmod q$, with the sign unchanged. The exact next digit at step $j$ is
$$
            a(j)=5^j a+\lfloor5^j\lambda\rfloor+\lfloor5^j\xi\rfloor.       \tag{4}
$$
For the first row the path is
$$
 1,\ 10,\ 55,\ 277,\ 1388,\ 6942,\ 34714,\ 173572,\ 867864,\
 4339327,\ 21696637 .
$$
For the second it begins $8,40,203,1018,5096$ and ends $9955186842,49775934213,248879671068,1244398355341$.

At the natural depth $u=2$ the first example has the same $q$ and next digit 6,942. The remaining five lifts are detected there. The larger match of ten refers to the earlier cut at 131. In contrast, $5^{t-2}\mid z+2r$ at the *final* reduced cut is imposed by its CRT for every $p/q$. Its presence alone has no selection power.

## 3. Exactly when this gives a real backward gain

Take $h=v_5(R)\ge1$, $2\le t=u+h<B$, $w=R/5^h$ and $r=gq$. Put
$$
 z=5^{t-2}w-2r,\qquad
 d=\frac{25Ez+Vr}{146}
  =\frac{E\,5^uR-(50E-V)r}{146}.                                \tag{5}
$$
Negative $u$ is allowed since $5^uR=5^t w$ is integral. By (1), $25z\equiv Uq\bmod L$ and $z\equiv-2r\bmod5^{t-2}$. Thus $z=J_tq-M_tp_t$ for an integer $p_t$, equal to the center in (3) up to translation by a multiple of $q$. The [integral descent](DESCENT5.md#3-the-smaller-rational-and-exact-reconstruction) proves $d\in\mathbb Z$ and $r\equiv A_{2B}d\bmod D$. The exact valuation follows from
$$
 146d+73r=E5^t w-Y(11+37Y+5Y^2+50Y^3)r.                        \tag{6}
$$
As $t<B$ and $5\nmid w$, $v_5(r+2d)=t$. Also $5\nmid d$ since $5\nmid gq$. These formulas use a signed $d$, which can be made positive by negating the whole vector.

Write $s=4B-t$ and $\epsilon=D X_{4B}-A_{2B}$, so $|\epsilon|<2Y^{-6}$ as in [WITNESS5 §4](WITNESS5.md#4-the-256-digit-rational-block). The center $c$ specified by $5^tDc=d(A_{2B}+D W(s,t))-r$ is integral. Since the congruence fails at $t+1$, $c+d a(s)\not\equiv0\bmod5$. Hence the center $y=5^h c-dW(s,h)$ at shift $s+h=4B-u$ admits **exactly $h$** backward places. The centers are primitive. Indeed $\gcd(q,p_t)=1$ by (3), and any common divisor of $d,c$ would allow division in the original lattice and then in $(q,p_t)$ by the inverse in DESCENT5. Finally $5\nmid d$ gives $\gcd(d,y)=1$.


**Why the correction is 50.** At any earlier depth $2\le u<B$, if the integer translation vanishes then
$$
 z_u=J_uq-M_up,\qquad R=(z_u+2gq)/5^{u-2}.
$$
The factor $5^{u-2}$ in the numerator is automatic for *all* $p,q$. Dividing it out before counting additional zeros is essential. With $T=25z$ the identity is $ET=146d-Vr$. Modulo $Y$ we have $E\equiv1$ and $V\equiv-23$, so
$$
 T+50r\equiv73(2d+r)\pmod Y.
$$
Among shifts $T+\kappa r$ the coefficient $\kappa$ is determined modulo $Y$ by this identity for a unit $r$. The same correction that isolates the backward row makes the denominator $L$ prime to 5. It works through depth $B$. Beyond that depth $11Y$ in (6) cannot be dropped.

### A size test that can be applied at the earlier cut

Write $P=dr/(5^uD)$. There are two distinct errors to budget. Substitution of (5) gives
$$
 P=\frac{qR}{L}-\frac{(50E-V)r^2}{146\cdot5^uD},\qquad
 d(dX_{4B-u}-y)=P+\frac{\epsilon d^2}{5^uD}.                     \tag{7}
$$
The corresponding signed product at $s$ is exactly $5^{-h}$ times the second expression. In particular the following two tests suffice, with no digits from the future beyond the smaller block used in (1).
$$
 \boxed{\quad
   \frac3{25}\le \frac{q|R|}{L}\le\frac9{20},\qquad
   5^{2B+u+2}\le (gq)^2\le5^{4B+u-2}.
 \quad}                                                        \tag{8}
$$
They hold in **both** rows of §1. They imply
$$
  1/10<|d|\cdot |d X_{4B-u}-y|<1/2,\qquad
  \frac1{10\cdot5^h}< |d|\cdot\|d X_{4B-u-h}\|<
                        \frac1{2\cdot5^h}.                      \tag{9}
$$

For the proof, $Y\ge625$ gives $0<50E-V<51E$ and $51Y^4/(146F)<7/20$. The correction in the first expression in (7) is less than $7/500$. Thus $0.106<|P|<0.464$. The tail term in (7) is bounded by
$$
       2Y^{-6}\frac{5^uD}{r^2}P^2
             < 2\frac{5^{2B+u}}{r^2}P^2\le 0.08P^2.
$$
The functions $v\mapsto v\pm0.08v^2$ increase on this interval. Substitution of its two endpoints proves (9). Both indicated centers are therefore nearest integers and both fractions are convergents. The actual gain in the product is exactly $5^h$.

**A weaker condition for zero.** Suppose only that $p/q$ is a nonfinal convergent of $\Omega_u$ and $5^{2B+u}\le r^2\le5^{4B+u}$. Keep the same hypothesis on $h,t$. Then $q|R|/L\le1$ gives $|P|<1.35$ and an upper bound of $1.35+2(1.35)^2<5$ for the absolute parent product. Consequently the score at $5^s|d|$ is below $5^{1-h}$. Unbounded valuations in this range would suffice for zero liminf of the original lift, even without a lower bound on the parent product. There is no proof here that such valuations occur. The use of a substantial lower bound on $r$ is deliberate. The [least-remainder construction](INVERSE5.md#4-forcing-a-backward-gain-with-the-least-possible-remainder) has arbitrarily long matches and loses to the omitted tail.

## 4. Why the large quotient has reversed neighbors

There is a second, directly visible relation to $J_t/M_t$. These are the **exact** common lengths outward from the shared central digit for the cases checked. The first differing digit in each pair was verified too.

| Earlier $B,u$ | Central digit | Reduced left against real right | Reduced right against real left |
|---|---:|---:|---:|
| $32,-3$ | 21,696,637 | 38 | 16 |
| $8192,3788$ | 491,695,192 | 7,219 | 9,556 |
| $131072,69043$ | 1,244,398,355,341 | 56,633 | 210,301 |

Here the real CF is $X_s$ at the **final** shift, not at $4B-u$. Each left word is read from the center outward. The first example begins on the reduced left and real right with $4,1,1,1,1,18,1,6,43,3$ in that order. On the opposite two sides it begins $5,4,1,24,1,1,3,1,2,10$. This reversal is between fractions. It does not assert a palindrome in either one.

To see the mechanism put $N=5^t D$, $H=N/g$, $\sigma=\operatorname{sgn}d$ and $\lambda=v/q$ where $v$ is the preceding denominator of $p_t/q$ at $J_t/M_t$. The following calculation assumes $q,|d|>1$ and $\operatorname{sgn}z=\operatorname{sgn}d$, as verified for the examples. At the rational ordinary cut the signed relation is
$$
          \frac{A_{2B}+D W(s,t)}g\,d-Hc=q.
$$
The unimodular inverse from $(q,p_t)$ to $(d,c)$ has $d=I q-Hp_t$ with $I=(25E J_t+Vg)/146$. Indeed substitution of $(1,0)$ and $(0,1)$ in (5) gives the two coefficients. Since $p_t v\equiv-\sigma\bmod q$, the number
$$
                 b=\frac{H-|d|v}{q}
$$
is integral. Reduce $b$ modulo $|d|$ to $\nu$. To check its orientation, let $p'/v$ be the previous reduced convergent, so $q p'-p_t v=\sigma$. Its lifted denominator is $d'=Iv-Hp'=-\sigma b$. The two lifted centers satisfy $d c'-c d'=-\sigma$ by the displayed relation. Hence $c\nu\equiv-1\bmod |d|$. With denominator made positive, the numerator is $\sigma c$ and the error sign is $\sigma$ in the examples. This gives precisely the preceding denominator of the real convergent.

The two **left** tails are therefore $\lambda=v/q$ and $\mu=\nu/|d|$. The exact rational inverse product is
$$
 S_0=\frac{N}{|d|r}=\lfloor b/|d|\rfloor+\lambda+\mu.
$$
The two observed inverse products are
$$
 S_{\rm red}=\frac{M_t}{q|z|},\qquad
 S_{\rm real}=S_0-\frac{\sigma N\epsilon}{r(r+\epsilon d)} .
$$
When both center digits are $\lfloor b/|d|\rfloor$, their **right** tails are respectively
$$
          \mu+(S_{\rm red}-S_0),\qquad \lambda+(S_{\rm real}-S_0).
$$
Thus each right tail is the other left tail up to an explicit error. The perturbations and the distances to continued-fraction cylinder endpoints determine the lengths in the table. This explains the mirror relation without assuming that fixed neighboring digits force a 5-adic match.

[mirror5.py](mirror5.py) checks $b,\nu$ and the center digit using exact divisions. For the real right tail it uses $-Y^2-4<Y^8\epsilon<-Y^2+4$, from the first differing grid term at $3(2B)$ and the remaining geometric series. It encloses that tail in a rational interval and verifies agreement of its two endpoint CFs through the first mismatch against the reduced left. The other comparison uses exact rational numbers. [Full output](mirror5.txt) includes the first distinct digit on each side.

### The same digit at intermediate cuts

There is an integer way to see the relation. Suppose the final next digit on both sides is $a_*=\lfloor b/|d|\rfloor$, with the signs and neighbors above. Then
$$
                 H=a_*q|d|+v|d|+\nu q .                          \tag{9a}
$$
For $1\le j\le h$ let $x_j,y_j$ be the least nonnegative residues
$$
        x_j\equiv -v/q,\qquad y_j\equiv-\nu/|d| \pmod{5^j}.
$$
They are well-defined since both denominators are units. Going **forward** $j$ places from the final cut multiplies the numerator modulo its denominator by $5^j$. In the reduced fraction the preceding denominator becomes $(v+x_jq)/5^j$. In the real fraction it becomes $(\nu+y_j|d|)/5^j$. In both cases the inverse product is divided by $5^j$. Therefore the two earlier next digits are respectively
$$
 \left\lfloor\frac{a_*-x_j}{5^j}\right\rfloor,\qquad
 \left\lfloor\frac{a_*-y_j}{5^j}\right\rfloor .
$$
The fractional right tail, between 0 and 1, cannot change either floor. These statements require the earlier vectors to be convergents, as ensured by the parent bounds in the examples.

For $j\le\min(h,t)$ we have $5^j\mid H$. Equation (9a) gives $a_*\equiv x_j+y_j\bmod5^j$, so the floors coincide and the shared earlier next digit $a_{\rm earlier}$ satisfies
$$
                a_*=5^j a_{\rm earlier}+x_j+y_j.                 \tag{9b}
$$
Thus the fractional correction in (4) can be accounted for by ordinary integer addition of two residue words. In the first case take $j=7$ from the cut 128. In the larger case take all 16 places.
$$
\begin{aligned}
 21696637
   &=277\cdot5^7+(3240341)_5+(0002131)_5\\
   &=277\cdot5^7+55721+291,\\[2mm]
 1244398355341
   &=8\cdot5^{16}+(0022421402103030)_5+(0314040032224301)_5\\
   &=8\cdot5^{16}+3148081640+20547148701 .
\end{aligned}
$$
The three additional steps before 128 in the first example are outside $j\le t$. Direct evaluation of the two floors gives the same digits at those cuts as well. The [comparison log](mirror5.txt) reports all 11 and 17 next digits. Equation (9b) explains the agreement after a successful match. The predictive test is still (2) at the earlier cut.

## 5. Fixed cuts without a known final witness

For an independent check take $u=B/2$ and scan the proper convergents of $\Omega_u$ subject to
$$
       5^{B+u/2+1}\le gq\le5^{2B-1},\qquad
       3/25\le q|R|/L\le9/20 .
$$
Take the greatest $h$ with $1\le h<B-u$, breaking ties by larger index. No comparison of final scores is used in selection. This rule implies (8) and guarantees the same three-pulse window. Indeed $|d|=|P|5^uD/r\ge Y^6$ by $|P|>0.106$ and $u\ge1$. The relative tail correction $|\epsilon d|/r$ is at most $0.08|P|<0.038$. Since $5Y\le r\le Y^2/5$, one has
$$
         5^{-t-7B}<|dX_s-c|<5^{-t-6B}.
$$
So the multiplier degree is at least $6B$ and the raw window ends after all seven grid tests and before the next one. This separates a property shared by all selected examples from the special depths of §1.

| $B$ | Eligible convergents including depth zero | Selected index | Next digit on $\Omega_u$ | $h$ | Final shift | Real inverse floor |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 15 | 65 | 4 | 1 | 111 | 22 |
| 64 | 33 | 151 | 3 | 2 | 222 | 83 |
| 128 | 56 | 277 | 2 | 2 | 446 | 84 |
| 256 | 125 | 655 | 2 | 2 | 894 | 80 |
| 512 | 219 | 876 | 4 | 3 | 1,789 | 604 |
| 1,024 | 536 | 2,052 | 1 | 4 | 3,580 | 1,423 |
| 2,048 | 966 | 5,352 | 5 | 5 | 7,163 | 18,483 |
| 4,096 | 1,879 | 10,307 | 2 | 4 | 14,332 | 1,790 |

The drop from five to four shows that the maximum need not grow at every doubling. These tests do not establish an asymptotic distribution or force unbounded gains.

## 6. A test on denominators only

The reversal leads to a sufficient criterion involving a single periodic rational per dyadic scale. No restriction on the next digit is needed.

Let $\delta=\gcd(C_0,L)$, $m=L/\delta>1$, and put
$$
  \omega_0=(C_0/\delta)^{-1}\bmod m,\qquad
  \omega_u=5^u\omega_0\bmod m,\qquad G_u=\omega_u/m .
$$
For negative $u$ take modular powers. In particular $(C_u/\delta)\omega_u\equiv1\bmod m$. This is the reverse rational of §2 up to reflection $G_u\mapsto1-G_u$. In fact $q_{n-1}(C_u/\delta)\equiv(-1)^{n-1}\bmod m$ by the final continuant determinant. The literal reversal equals $q_{n-1}/m$. Reflection can change the initial digit and the index convention, so the first witness has index 92 in the literal reversal but 93 for $G_{-3}$. A trailing digit 1 can also be absorbed into the preceding digit. Both conventions give the same denominator at the hit. The factor $\delta$ cannot be omitted in general. It equals 13 for $B=2048$.

**Claim.** Take a nonfinal convergent $P'/Q$ of $G_u$ with
$$
    Y^2\ \le\ \frac{\delta Q}{146}5^{u/2}\ \le\ Y^3,\qquad
    h=\min\big(v_5(Q),B-u\big)>0,\qquad 2\le t=u+h\le B .          \tag{10}
$$
There is a unit multiplier $d$ with
$$
                 |d|\,\|dX_{4B-t}\|<4\cdot 5^{-h}.               \tag{11}
$$
In particular at the single fixed rule $u=B/2$ it would suffice to prove unbounded valuations of denominators in
$$
                  5^{7B/4}\le\delta Q/146\le5^{11B/4}.
$$
**Why unbounded valuations suffice at this cut.** Each scale has a finite continued fraction. From unbounded $v_5(Q)$ choose hits with $v_5(Q)\to\infty$. Then $B\to\infty$ and $h=\min(v_5(Q),B/2)\to\infty$. Set $s=4B-t\ge3B$ and $n=5^s|d|$. Since $5\nmid d$,
$$
 n|n|_5\|nx\|=|d|\,\|d X_s\|<4\cdot5^{-h}.
$$
Here $n\to\infty$, so nonnegativity gives $L_5(x)=0$. A positive liminf would therefore force a uniform valuation bound **in this window**. Unboundedness there remains open. For varying $u$ the required quantity is the capped depth $h$, since $B-u$ might stay bounded.

[Doubling at this fixed cut](DOUBLING5.md) gives the full continuant transition, a lifting law for the penultimate denominator, and the distinction between those endpoint hits and the moving middle. The [return test](VISITS5.md) concerns the middle itself.

**Proof.** Write $e=\omega_u Q-mP'$, $q=|e|$, and $R=\operatorname{sgn}(e)\delta Q$. Since $P',Q$ are coprime and $5\mid Q$, we have $5\nmid q$. Also $R\equiv C_u q\bmod L$. Indeed multiplying $e$ by $C_u/\delta$ gives $Q$ modulo $m$. There is therefore an integer $p$ with (2). The ordinary convergent inequality gives $q\delta Q\le L$. Consequently $r=gq\le146F/(\delta Q)\le Y^2 5^{u/2}$.

Use (5) with $w=R/5^h$. If the cap $B-u$ is attained then (6) still gives $5^t\mid r+2d$ and $5\nmid d$ even though the exact depth may be larger. The congruences yielding (5) apply also at $t=B$. The other side of (10) gives
$$
 |d|\le E\,5^{u/2}\big(Y^3+(51/146)Y^2\big).
$$
Hence $|P|<1+7/20$ in (7), and the absolute tail term is at most $2(E/F)(1+51/(146Y))^2$. Their sum is below 4. Scaling by $5^{-h}$ proves (11), and $4B-t\ge3B$ gives cofinality.

The [direct reverse checker](reverse5.py) constructs $\omega_0$ from the smaller block, scans denominators of $G_u$ and chooses the first maximum of $v_5(Q)$ within (10). It retrieves all three displayed multipliers without looking at the final quotient. At $B=131072,u=69043$ there are 177,698 denominators in the interval. Exactly one has valuation 16 and the next highest valuation is 7. The [reverse log](reverse5.txt) and [fixed-cut reverse controls](reverse5-controls.txt) use the wider interval (10). The controls in §5 impose stronger conditions to get exactly the ordinary-quality parent and three-pulse window.

## 7. A converse with a one-place loss

The test in (10) also captures good real approximations inside a central height range. For any primitive integer pair $d,c$ with $5\nmid d$, let $s=4B-t$, $2\le t<B$, $h\ge2$, $u=t-h$, and $k=5^{u/2}$. Assume
$$
 \boxed{\quad 5 kY^6\le |d|\le kY^7,\qquad
              5^h |d|\cdot |dX_s-c|<1/2 .\quad}                \tag{12}
$$
Then $G_{u+1}$ has a nonfinal convergent with denominator $Q_1$ satisfying (10) at $u+1$ and $v_5(Q_1)\ge h-1$. Equality holds when $c+d a(s)\not\equiv0\bmod5$. Both main examples meet (12). In particular this is a necessity result within that band, not an equivalence for arbitrary real approximations.

**Proof.** Let $r=d(A_{2B}+D W(s,t))-5^tDc$. Simultaneously negate $d,c$ if needed to have $r>0$. It is nonzero since $r\equiv-2d\bmod5$. Set $q=r/g$. By the integral descent, $q$ is a positive 5-adic unit. Write
$$
 T=(146d-Vr)/E,\qquad R=(T+50r)/5^u.
$$
The lattice at $t$ gives $T+50r=5^t(C_t q-Lp_t)$ for an integer $p_t$ with $\gcd(p_t,q)=1$. Indeed this is just the parameterization of $z=T/25$ in (5) with the translated representative of $J_t$. The inverse correspondence is integral, so a common factor would divide $c,d$. The number $R_1=R/5$ is therefore integral and
$$
 R_1=C_{u+1}q-Lp_1,\qquad \gcd(p_1,q)=1.
$$
Here $p_1$ is $5^{h-1}p_t$ minus a multiple of $q$, by (3). Equation (6) gives the claim about the exact valuation if $t$ cannot be increased.

Put $a=|d|/(kY^6)\in[5,Y]$. First,
$$
 \frac{r}{kY^2}\le\frac{1}{2a}+\frac{2a}{Y^2}<0.11.
$$
This follows from the bound on $|r+\epsilon d|$ in (12). In the expression for $R$ above it gives
$$
 \left| \frac{|R|k}{146Y^2}-a\,\frac{Y^4}{E}\right|
   <\frac{51}{146}\cdot0.11<0.04 .
$$
Thus $4.9<|R|k/(146Y^2)<Y+0.04$. Passing to $R_1$ at $u+1$ divides this ratio by $\sqrt5$ and places it in $[1,Y]$ as required by (10).

Next $|\epsilon|\le(1+4/Y^2)Y^{-6}$ by the same grid comparison as in §4. Equation (7) gives
$$
 \frac{q|R|}{L}
 <\tfrac12+(1+4/Y^2)\frac{Y^8}{D}
       +\tfrac7{20}(0.11)^2 <1.52.
$$
The extra step thus puts $q|R_1|/L$ below $1/2$. Let $c_1=C_{u+1}/\delta$, $m=L/\delta$, $\omega=\omega_{u+1}$ as in §6. Define $Z=R_1/\delta=c_1q-mp_1$ and $P_1=(\omega Z-q)/m$. These are integers and the map from $(q,p_1)$ to $(Z,P_1)$ has determinant $-1$. The resulting reduced fraction $P_1/Z$ satisfies
$$
           |Z|\cdot|ZG_{u+1}-P_1|=q|R_1|/L<1/2.
$$
It is a proper convergent by Legendre's criterion, with $Q_1=|Z|$. As $5\nmid\delta$ this preserves the indicated valuation. The one-place loss guarantees the strict continued-fraction condition. In the two main examples it is unnecessary because the earlier products already satisfy (8).

## Reproduction

Run with Python 3.10 or later from the project root. Only the standard library is used. The [parent checker](parent5.py) reads the two peaks and a third control from their earlier cuts. The third case is checked by the direct interval bound in (7) without the optional sufficient test (8). The [mirror checker](mirror5.py) includes the same three reconstructions.

~~~text
python -B lifting/parent5.py --case 32 -3
python -B lifting/parent5.py --controls
python -B lifting/mirror5.py
python -B lifting/reverse5.py
python -B lifting/reverse5.py --case 2048 1024
python -B lifting/reverse5.py --controls
python -B lifting/parent5_check.py
~~~

For a new scale use `reverse5.py --case B U` with the dyadic block length $B\ge4$ and the earlier depth $u<B$. The earlier real shift is $4B-u$. The reported inverse lower bound uses the analytic tail estimate. The `parent5.py` and `mirror5.py` examples additionally test the specific stronger properties of the displayed hits.

See the [fixed-cut log](parent5-controls.txt) and [three reconstructions and mirror checks](mirror5.txt). The latter computes the new cut using only the smaller word, then separately rebuilds $A_{2B}$ to verify the original center, its first failed backward step, the error window and the inverse floor. The [small-scale checker](parent5_check.py) tests every cut $-3\le u<B$ for $B=4,8,16,32,64,128$. The [cross-check log](parent5-checks.txt) records 270 cuts, 15,670 next-quotient checks, 7,238 direct prefix inequalities and 1,085 applications of the converse. Counts include checks made under both forward and reverse descriptions. The proofs in this note are mathematical arguments with exact computational checks and have not been formalized in Lean.
