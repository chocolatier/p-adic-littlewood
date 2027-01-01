# Exact extrema for every dyadic class of the ordinary base-5 lift

This extends [the optimization at shift 121](../../lifting/WITNESS5.md) to both ends of every shift class. The argument is a draft with a [finite certificate](extrema5.py). It applies to the ordinary digits $0,2,3$ only.

For nonzero integers $n$, let $a(n)$ be $2,3,0$ according as the odd part of $n$ modulo 8 is $1,5,$ or anything else. Assign $a(0)=0$ for the singular minimum below. Write $X_s=\sum_{j\ge1}a(s+j)5^{-j}$ for $s\ge0$.

## Four states

Fix a power of two $B$, $0\le s_0<4B$, and consider all shifts $s=s_0+4Bk$ for integers $k\ge0$. If $B\nmid s_0+j$, the digit is independent of $k$ since adding $4B$ preserves the odd part modulo 8. At the remaining positions $s_0+j=Bi$ the digit is $a(i+4k)$, starting with $h=\lfloor s_0/B\rfloor+1$. Lexicographic order agrees strictly with real order, since the tail range after the first difference costs at most $3/4$ of a unit at that place.

In the closure of this class the extremal grid digits are as follows, for all $i\ge h$.

| $h$ | Minimum | Maximum |
|---|---|---|
| 1 | $a(i)$ | $a(4-7i)$ |
| 2 | $a(i-4)$ | $a(8-7i)$ |
| 3 or 4 | $a(i-4)$ | $a(16-7i)$ |

To prove this, the following prefix comparisons each force one residue $k\equiv r\bmod8$. The last entry in each triple is the next state.

| $h$ | Least prefix | $r$ | Next | Greatest prefix | $r$ | Next |
|---|---|---|---|---|---|---|
| 1 | 2202 | 0 | 1 | 300323 | 1 | 1 |
| 2 | 0002202 | 7 | 4 | 30030032203 | 2 | 2 |
| 3 | 002202 | 7 | 4 | 033 | 4 | 3 |
| 4 | 02202 | 7 | 4 | 33 | 4 | 3 |

Here is an exhaustive check of the table using small integers. Write $k=u+64m$ with $0\le u<64$. In each displayed comparison $1\le i\le12$, so only one multiple of 64 at most can occur among $i+4u$. All other letters are fixed under adding $256m$. For a multiple $64t$ we have $1\le t\le4$. The possibilities for $a(t+4m)$ in order of $t$ are $\{2,3\},\{0,2,3\},\{0\},\{0,2,3\}$, all attained for $0\le m\le4$. Thus the 320 comparisons per entry in the script certify the whole table.

Write $k=r+8l$. The only varying positions are those with $i+4r=8j$, where the digit is $a(j+4l)$. This gives the next state $\lceil(h+4r)/8\rceil$. Deleting fixed positions preserves order, so the extremization repeats with this state. The maximal residues are constant along each path, producing $k\to-r/7$ in the 2-adics, realized in the limit by $k_m=r(8^m-1)/7$. Multiplication by $-7\equiv1\bmod8$ preserves odd parts modulo 8. No maximal coordinate has zero argument. The minimum for $h=1$ uses $k=0$. All other minima use $k\to-1$, with one unresolved position $i=4$. Its smallest possible digit is 0, simultaneously attained along $k_m=3\cdot8^m-1$ since $a(4+4k_m)=a(12)=0$. This explains the value assigned at zero. The forced residues preclude realization of these last minima or any maxima by a nonnegative integer $k$.

## The second exceptional denominator

Let $d,c$ be the 161-digit denominator and its center in the row labeled 2271 of [the scan](../../lifting/envelope5.py). The shift class is $2271\bmod4096$ by the 408-digit classification. Here $B=1024,h=3$. The exact bounds in the optional scan check give $0<dX_s-c<1/2$ throughout the class. Therefore
$$
\inf_{k\ge0}d\|dX_{2271+4096k}\|
=d(dY-c),\qquad Y=\sum_{j\ge1} a(j-1825)5^{-j}.
$$
Indeed $2271-4096=-1825$ and the formula also holds off the grid. Along $s_m=12288\cdot8^m-1825$ for $m\ge1$ the products strictly decrease to this value. Put $S=1024\cdot8^m$. The two digit arguments are $t=j-1825$ and $t+12S$. They give identical letters for $-1824\le t<S$, by off-grid periodicity and the assigned value at zero. At $t=S$ the letters are 2 and 3. This also locates the first difference of successive approximants.

## Any finite denominator bound

For fixed $D$ the infimum over shifts and $1\le d\le D$ is the minimum of a finite list of exact endpoint scores. To see termination, no sequence in the shift closure is eventually periodic. For any proposed period $P=2^t w$ with $w$ odd, each window of length $8\cdot2^t+2P$ contains indices $n,n+2P$ with $n/2^t\equiv1\bmod8$ in the original sequence. Their digits are 2 and 0. Hence no such window is $P$-periodic, and the prohibition passes to the closure. In particular all represented real numbers are irrational.

Take $B\ge L$. Split each class further by specifying its first grid digit $v=a(h+4k)$. All members now agree on at least $L$ digits since the next grid digit occurs after position $B$. The same finite comparison, this time taking the entire prefix from $h$ through 12 and restricting to first letter $v$, gives these forced residues.

| $h$ | $v$ | Least $r$ | Greatest $r$ |
|---|---|---|---|
| 1 | 2 | 0 | 2 |
| 1 | 3 | 7 | 1 |
| 2 | 0 | 7 | 1 |
| 2 | 2 | 0 | 4 |
| 2 | 3 | 6 | 2 |
| 3 | 0 | 7 | 4 |
| 4 | 0 | 7 | 2 |
| 4 | 2 | 7 | 0 |
| 4 | 3 | 7 | 4 |

After a forced residue, the restriction disappears unless $8\mid h+4r$. The only exceptions are the three minima at $h=4$. These repeat their state and yield $a(i-4)$ with the assigned digit at zero replaced by $v$, realized in the limit by $k_m=t\cdot8^m-1$ with $a(t)=v$.

Increase $L$ until every refined interval avoids all rationals $c/d$ in $[0,1]$ with $1\le d\le D$. Rational bounds from the common digit prefixes suffice. This succeeds since the compact closure avoids this finite set and interval lengths are at most $5^{-L}$. On each interval, each function $y\mapsto d\|dy\|$ is concave, being the minimum of the two affine distances scaled by $d$ between consecutive grid points. Its minimum is therefore at one of the two calculated endpoints. This is a finite representation of the infimum, with no claim of efficient comparison of arbitrary endpoint values. It gives no uniform positive lower bound as $D$ increases.

## Connection to continued-fraction limit words

Center windows at $t\cdot8^m$ with $t=1,3,5$. For every fixed nonzero offset $j$, the letter eventually equals $a(j)$, while the center is respectively $2,0,3$. Every finite factor of the original word repeats with bounded gaps since the finitely many letters at its defining positions share a common power-of-two period. Thus any injective coding of the alphabet by positive continued-fraction digits gives the one-letter configuration in [the complexity argument, §6](../../COMPLEXITY-GAP.md). The application to such a coding depends on that draft's obstruction. This is a different number from the base-5 evaluation.

Run the checks from the project root with **python -B coordination/B/extrema5.py --scan**. The optional scan reuses the original enumeration. The four-state certificate itself is independent of it.
