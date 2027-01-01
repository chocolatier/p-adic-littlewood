# Computing the full continuant without the full rational

This supplies $G_B$ and $\delta$ in [the doubling formula](DOUBLING5.md#1-which-row-moves). For $b\ge9$, $B=2^b$ one can compute $K_b\bmod5^k$ with bit complexity polynomial in $b+k$. The full rational would have order $2^b$ digits. The method computes the endpoint matrix only. It does not recover arbitrary intermediate convergents in this time.

## 1. The inverse on each factor

Use $g=6B$, $X=5^{B/2}$, $Y=X^2$, $F=Y^4-1$, $L=146F/g$, $c=C_{B/2}$, $m=L/\delta$, $\delta=\gcd(c,L)$ and $\omega=(c/\delta)^{-1}\bmod m$. Write
$$
 y_i=5^{2^i},\quad E_i=y_i^4+1,\quad p_i=E_i/2,\quad
 L=L_0\prod_{i<b}p_i,\qquad L_0=16\cdot13\cdot73=15184.
$$
The odd $p_i$ are pairwise coprime and prime to $L_0$ by the orders of 5 in [SCALES5](SCALES5.md#2-the-rational-blocks-are-related-across-scales). The letter $p_i$ denotes a factor which can be composite.

For $j=b-i$, do polynomial arithmetic in $\mathbb Q[z]/(z^4+1)$, always taking representatives of degree at most 3. Put
$$
 \begin{aligned}
 X_j&=z^{2^{j-1}},\quad Y_j=X_j^2,\\
 A_1&=2z^3-5z^2-1,\qquad A_j=2^{j-1}z^2(2z-5)\quad(j\ge2),\\
 N_j&=2X_jA_j,\qquad H_j=146+(100-V_2(Y_j))A_j,\\
 R_j/D_j&=N_j/H_j ,
 \end{aligned}                                                       \tag{1}
$$
where $R_j$ has integer coefficients and $D_j$ is the least common positive denominator. These are local polynomials, distinct from the block integers $A_B$. Here $X_j$ is $z,z^2,-1,1$ for $j=1,2,3,\ge4$, respectively.

By the last-row lattice identity at remainder $g$,
$$
  2X A_{2B}c\equiv g[146+(100-V_2(Y))A_{2B}]\pmod F.              \tag{2}
$$
Indeed $146d=E Xc-(50E-V_2(Y))g$ and $A_{2B}d\equiv g\bmod EF$, with $E=Y^4+1$. At $p_i$, [SCALES5 (9)](SCALES5.md#2-the-rational-blocks-are-related-across-scales) gives $A_{2B}\equiv A_j(y_i)$ and $N_j(y_i)$ is a unit. Multiply (2) by $R_j(y_i)$ and use the polynomial identity $H_jR_j=N_jD_j$ modulo $z^4+1$. This proves
$$
          c R_j(y_i)\equiv g D_j\pmod {p_i}.                       \tag{3}
$$
No inversion of $D_j$ modulo $p_i$ is needed.

For $j=1,2,3$, direct inversion gives $D_j=2315441561,263733626017,3206365541259$ and cubic coefficients $-21739835,-6475392,601962088$. For $j\ge4$, put $n=2^j$. Then $N_j=n(2z^3-5z^2)$ and $H_j=146+88N_j$. The reduction of $H_j$ modulo 5 is $1+176n z^3$, a unit since a root of $z^4+1$ in characteristic 5 has order 8 and its cube cannot belong to $\mathbb F_5$. Hence $5\nmid D_j$. Also $H_j^{-1}$ is
$$
 \frac{(146-440n z^2-176n z^3)(a-dz^2)}{a^2+d^2},
 \quad a=146^2-440^2n^2,\qquad d=176^2 n^2-2\cdot146\cdot440n .
$$
It follows that $R_j/D_j=(1-146H_j^{-1})/88$ has nonzero cubic coefficient and all the rational heights in (1) are $2^{O(j)}$.

## 2. Two congruences for a single integer

Define
$$
 d_i=292\cdot2^{b-i}D_{b-i},\quad H=L_0\,\operatorname{lcm}_{i<b}d_i,\quad
 h_i=H/d_i,\quad S=\sum_{i<b}h_i R_{b-i}(y_i)L/p_i .
$$
Here $5\nmid H$ and $\log H=O(b^2)$. By (3), $\gcd(c,p_i)\mid D_{b-i}$ since $p_i$ is prime to $g$. Pairwise coprimality of the $p_i$ gives $\delta\mid H$. In particular $\delta=\exp(O(b^2))=5^{o(B)}$.

Let $u_i=(cR_{b-i}(y_i)-gD_{b-i})/p_i$. The exact telescoping identity
$$
 \frac1L+\sum_{i<b}\frac{g}{292\cdot 2^{b-i}p_i}=\frac1{L_0}
$$
comes from $2/(t^2-1)=1/(t-1)-1/(t+1)$, starting at $t=5^4$. Consequently
$$
 W=\frac{cS+H}{L}=\frac{H}{L_0}+\sum_{i<b}h_i u_i\in\mathbb Z.     \tag{4}
$$

Put $a=c/\delta$. The two congruences
$$
              mJ\equiv\delta S,\qquad aJ\equiv\delta W\pmod H     \tag{5}
$$
are compatible since $mW=aS+H/\delta$. More explicitly, if $rm+sa=1$ then $J\equiv\delta(rS+sW)\bmod H$. The solution is unique because $\gcd(a,m)=1$. Choose the representative in the open interval
$$
 Z<J<Z+H,\qquad Z=\delta^2 S/L=\delta^2\sum_{i<b} h_i R_{b-i}(y_i)/p_i .
$$
Then
$$
                     \boxed{\,G_B=(J-Z)/H.\,}                    \tag{6}
$$

To check the endpoint issue, take any solution in $[Z,Z+H)$. The first congruence gives $\omega_0=m(J-Z)/H\in\mathbb Z$. By (4) the second gives $a(J-Z)/H\equiv1/m\bmod1$. Thus $a\omega_0\equiv1\bmod m$ and $0<\omega_0<m$ because $m>1$. Already $L>H$ for $b\ge9$. For example the formulas in §1 give $D_j\le 2^{4j+37}$, hence $\log_2 H\le14+46b+5b(b+1)/2$ while $L=73(5^{4B}-1)/(3B)$. This also proves (6). All denominators in (6) are units at 5.

## 3. Keeping all the arithmetic small

It suffices to get $R_j(y_i)L/p_i$ and $u_i$ modulo $d_i$, because each enters (4) or (5) multiplied by $h_i$. The terms $L/p_i$ are available using the product of the other factors. The following gives the exact division in $u_i$ without evaluating a full block.

Use the polynomials and phase from [DOUBLING5 (4)](DOUBLING5.md#2-exact-rotation-of-the-inverse-layers) and put
$$
 B_i(z)=4^i
 \begin{cases}
       G_1 W_1(z)&j=1,\\
       G_0 W_0(z)&j=2,\\
       G_0 V_0(z)&j=3,\\
       -G_0 V_0(z)&j\ge4 .
 \end{cases}
$$
Writing $f_i=F/E_i$ gives
$$
 g C c=146\left(M_b^* F+\sum_{i<b} f_i B_i(y_i)+4^bG_2 W_2(X)\right).
                                                                    \tag{7}
$$
The products $f_i$ and the sums $\sum_{\ell\ne i}F B_\ell(y_\ell)/(E_i E_\ell)$ are the constant and linear coefficients of $624\prod_{\ell\ne i}(E_\ell+t B_\ell(y_\ell))$ modulo $t^2$.

For the self term, at $z=y_i$, write $f_i=-2^j+(z^4+1)e$. If $v=z^4$, use
$$
 f^{(1)}=v-1,\quad e^{(1)}=1,\qquad
 f^{(s+1)}=(v^{2^s}+1)f^{(s)},\qquad
 e^{(s+1)}=(v^{2^s}+1)e^{(s)}-2^s f^{(s)} .
$$
This gives $f^{(j)}=f_i$, $e^{(j)}=e$. Also $X=X_j(z)+(z^4+1)w$ with $w=0,0,1,f^{(j-3)}$ for $j=1,2,3,\ge4$. Use the divided difference of $W_2$ to expand $W_2(X)$ around $X_j(z)$. In calculating $(g C c) R_j(y_i)-g^2 C D_j$, all terms are now explicitly multiples of $E_i$ except the fixed-polynomial expression
$$
 146 R_j(z)\left[-2^j B_i(z)+4^b G_2 W_2(X_j(z))\right]-g^2 C D_j .
$$
This too is divisible in $\mathbb Z[z]$ by $z^4+1$. For example reduce $W_2(X_j)=(100-V_2(Y_j))/X_j$ in the quotient and use
$$
         -2^j B_i(z) = \frac{g^2 C}{2 X_j A_j}
               \quad\bmod(z^4+1)
$$
from the three polynomial inverse identities of SCALES5. This leaves $g^2 C(H_j R_j/N_j-D_j)=0$ after using $146\cdot4^bG_2=g^2 C/2$. The code performs the exact polynomial division after extracting $4^i$. Twice the resulting total quotient divided by $gC$ gives $u_i$. Evaluating the numerator modulo $gC d_i$ suffices for that last division, even at common primes.

Thus all of (5) is accessible using polynomial bit lengths. One may compute $\delta=\gcd(c,L,H)$ and then $a,m$ modulo $H$ by evaluating (7) modulo $gC H\delta$. The implementation works separately modulo $L_0d_i$ and merges by the generalized Chinese remainder theorem. It allows common factors between these moduli.

## 4. The real choice has a short certificate

Even a small-bit expression for $J\bmod H$ would be insufficient if $Z$ could lie too close to an integer to choose a representative. Put
$$
 M=1+2\delta^2\sum_{i<b}h_i\|R_{b-i}\|_1,
$$
where $\|\cdot\|_1$ sums absolute coefficients. Choose $r$ least with $z=5^{2^r}>8M$. If $r+3\ge b$, the sum for $Z$ can be evaluated directly within the bit bound. Otherwise multiply $Z$ by $z^4-1$. All terms with $i<r$ become integral. Expanding the remaining terms in powers of $z^{-1}$ gives integer coefficients bounded by $2M$ in absolute value. The first fractional coefficient is
$$
           -4\delta^2 h_r [t^3]R_{b-r}(t)\ne0 .
$$
Only $i=r$ contributes since subsequent exponents are even. The tail beyond that coefficient is bounded by $2M/(z(z-1))$, so $\|(z^4-1)Z\|\ge1/(2z)$ and $\|Z\|\ge1/(2z^5)$. Dropping $i\ge r+3$ costs at most $M/z^8$. This cannot change the required integer. The program checks the distance from the two boundaries on the truncated rational as well.

Here $\log M=O(b^2)$, so $\log z=O(b^2)$ and all real-side integer sizes used above are polynomial in $b$. The modular side of (6) uses repeated squaring modulo $5^k$. For $k>B/8$ the top row can likewise be evaluated directly from (7) modulo $gC5^k$. The [program](continuant5.py) uses [the shorter recurrence](DOUBLING5.md#3-the-5-adic-recurrence-and-the-endpoint-hits) whenever possible.

The [audit](continuant5.txt) compares every entry modulo $5^{32}$ and the full cancellation divisor to literal continued fractions for $9\le b\le17$. The $b=297,298$ calculations use (1)–(7) and the short certificate. They do not expand either full rational.
