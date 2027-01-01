# Four pulses for the 957-digit witness

Here $s=24395$, $L=956$, $M=969$. The multiplier $d$ and center $c$ are those at this shift in [the compact check](compact5.txt). The real bound is $d\|dX_s\|<1/2933279097$. We vary only the integer coefficients of $Q$ of degree at most $L$, with $Q(5)=d$, using the [carry convention](WITNESS5.md).

## 1. Two exact polynomials

Put $B=128$ and define
$$
 \begin{aligned}
 P_1(Y)&=2-2Y+Y^2-4Y^3,\\
 P_2(Y)&=-1+6Y+2Y^2+7Y^3,\\
 D_i(T)&=(T^{4B}-1)P_i(T^B),\quad E_i=D_i(5),\quad
 \lambda_i=d/E_i .
 \end{aligned}
$$
Both $E_i$ are units at 5. With $e_j$ the $j$-th coordinate vector the two raw output vectors are
$$
 \begin{aligned}
 H D_1 &= 5e_{53}+6e_{309}-13e_{565}+5e_{693},\\
 H D_2 &= -13e_{309}-5e_{437}+19e_{565}+5e_{821}.
 \end{aligned}
\tag{1}
$$
Here $H_{ji}=a(s+j+i)$, $1\le j\le M$, $0\le i\le L$, and a polynomial argument means its coefficient column. One can check (1) on an eight-by-four array. Off the $B$-grid subtracting positions $4B$ apart gives zero. At the positions $53,181,\ldots,949$ the array in [BALANCE5 (4)](BALANCE5.md#3-six-nonzero-raw-columns-suffice-modulo-every-power) is
$$
 \begin{pmatrix}
 0&2&1&-2\\2&1&-2&0\\1&-2&0&0\\-2&0&0&-1\\
 0&0&-1&3\\0&-1&3&0\\-1&3&0&-2\\3&0&-2&1
 \end{pmatrix}.
$$

**Classification.** The minimum raw support is **2 modulo 5, 3 modulo 25, and 4 at every higher precision**. For $k\ge7$ the entire list of residue polynomials with at most four nonzero raw positions modulo $5^k$ is
$$
 Q\equiv\lambda_1D_1\quad\text{or}\quad Q\equiv\lambda_2D_2\pmod{5^k}.
\tag{2}
$$
The minimum support of the **carries** $C_1,\ldots,C_M$ is 2 modulo 5 and 5 modulo 25. At higher precision this gives a lower bound of 5, with no claim of equality. Both choices in (2) have integral representatives of value exactly $d$ at every precision by [the rounding lemma](BALANCE5.md#2-an-integer-rounding-lemma). Actual coefficients and integer carries are in [the CSV](balanced-24395.csv).

## 2. Exhaustion

Here are the counts of distinct raw vectors with fixed value of $d$ and support at most four. The corresponding carry vector counts match the first row modulo 5. At 25 no such carry vector survives.

| Modulus | Support 2 | Support 3 | Support 4 |
|---:|---:|---:|---:|
| 5 | 11 | 3,315 | 868,928 |
| 25 | 0 | 22 | 16,260 |
| 125 | 0 | 0 | 734 |
| 625 | 0 | 0 | 51 |
| 3,125 | 0 | 0 | 13 |
| 15,625 | 0 | 0 | 3 |
| 78,125 | 0 | 0 | 2 |

Weights zero and one never occur. A carry vector of weight five modulo 25 is
$$
 20e_1+11e_{29}+5e_{86}+2e_{705}+9e_{839}.
$$

The [Python check builder](four5.py) works modulo $5^7$. The leading $957$-square of $H$ has unit determinant, so it has a left inverse. A single elimination gives twelve independent rows $W$ killing $H$, and three additional tests $t_0,t_L,t$ with
$$
 t_0H=e_0^{\mathsf T},\qquad t_LH=e_L^{\mathsf T},\qquad
 tH=(1,5,\ldots,5^L).
$$
Here column indices start at 0. All these identities and a unit minor of $W$ are checked directly. The largest intermediate products fit in signed 64-bit integers. The raw test is $Wy=0$, $ty=d$. These conditions are necessary and sufficient at every lower precision too, since $W$ has identity on the last twelve columns. A residue polynomial with the right value modulo the modulus can be made exact by changing the constant coefficient by a multiple of the modulus.

For the carry test start with the actual ordinary carry vector $C^0$, omitting the initial carry. Adding $(T-5)R$ to the multiplier polynomial changes the vector by $-H_{[:,1:L]}R$ where this notation includes column $L$. Consequently $W(y-C^0)=0$ and $t_0(y-C^0)=0$ are necessary and sufficient, by the same full rank. Modulo 5 the raw vector is the negative carry vector.

The [Rust search](four5.rs) stores each field column in 13 four-bit slots. Additions of two reduced digits give $0,\ldots,8$, and the biased differences give $1,\ldots,9$. Adding 3 sets the high bit exactly for entries at least 5. This tests the reduction independently in every slot.

To exhaust the field solutions, at a third position $j$ keep every pair of nonzero terms at strictly smaller positions. Subtract the third term and either no more terms or one at any larger position. A hash table retrieves **all** earlier pairs giving the desired sum, with full equality tested after hashing. Positions in increasing order ensure each output occurs once. Weights up to two are tested separately. When lifting from modulus $m$ to $5m$, subtract the old vector's check and divide the difference by $m$. Solve for the missing digit plane over $\mathbb F_5$. An already occupied position stays occupied. With two or three occupied positions enumerate their new digits and all possible additional positions up to the budget, using a final single-term lookup. With four positions solve the four-column linear system, retaining **all** choices of free variables. Each level checks sorted uniqueness, all support restrictions and the original congruences again.

At $5^7$ the two remaining vectors are exactly (1) scaled by $\lambda_i$. Neither can change support on a further lift. For each support the four raw check columns are independent modulo 5, verified over all $5^4$ combinations. Subtract two lifts at the first differing digit to see uniqueness forever. Conversely (1) gives existence. The rank of $H$ then gives (2).

Reproduce [the log](four5.txt) from the project root with NumPy and Rust installed. Change the executable path if needed.

~~~text
rustc -O lifting/four5.rs -o .work/four5.exe
python -B lifting/four5.py --solver .work/four5.exe
~~~

## 3. What the integer carries must do

Evaluate the two recursions over $\mathbb Q_5$ with coefficients $\lambda_iD_i$ and the actual center $c$. Both initial carries are units. One direct check uses $C_0 E_i=cE_i-d\sum_j(D_i)_j W(s,j)$, an integer. It is nonzero modulo 5 in both cases. Between raw pulses the valuation increases by one at each step, and at a pulse it resets to the valuation of the coefficient in (1), since that is strictly below the incoming valuation plus one.

| Template | Successive pairs $(j,v_5(C_j))$ at the start and at resets | Largest valuation through 969 |
|---|---|---:|
| $D_1$ | $(0,0),(53,1),(309,0),(565,0),(693,1)$ | 277 |
| $D_2$ | $(0,0),(309,0),(437,1),(565,0),(821,1)$ | 308 |

These valuation profiles hold for actual integer recodings truncated at precision $k$, in the sense of $\min(v_5,k)$. Thus at $k\ge309$ all 969 carries are nonzero modulo $5^k$ in **every** four-pulse solution.

For $k\ge7$ and $m=5^k$, each such integer solution satisfies
$$
 \max |q_i|\ge m/8,\qquad \max_{0\le j\le M}|C_j|\ge m/6 .
$$
Indeed $\gcd(d,E_i)=4$ for both templates, with $|E_i|>4$. If all coefficients had size below $m/8$, the relations $(D_i)_0 q_j=(D_i)_j q_0$ modulo $m$ would be exact by the triangle inequality. Primitivity of $D_i$ would force $E_i\mid d$. If all carries had size below $m/6$, the same inequality on $5C_{j-1}-C_j$ would force all raw entries outside the four positions to be exactly zero. Apply (2) to this same integer polynomial at arbitrarily high precision. The support already distinguishes the two choices modulo $5^7$, so this forces exact proportionality again. In contrast, when we impose no raw residue pattern, the signed representation in [BALANCE5](BALANCE5.md) has carries between $-10$ and 9.

## 4. Every dyadic dilation

For each power of two $b\ge1$, take shift $bs$, degree bound $bL$ and $bM$ raw entries. For every multiplier $d'$ prime to 5 the **raw** minima in §1 still hold. At $k\ge7$ the two residue polynomials now are
$$
 \frac{d'}{D_i(5^b)}D_i(T^b),\qquad i=1,2.
$$
No analogous conclusion is needed about a center or a small real error after dilation.

Group the output as $(U_{jb-r})_{j=1}^M$ for $0\le r<b$ and subtract rows four places apart in each group. Write $\Delta$ for this last difference. Off the $b$-grid the input differences vanish, so the grouped differences are $\Delta H(q_{ib})$ for $r=0$ and $\Delta H_- (q_{ib+r})$ for $r>0$, where $H_-$ deletes the last column. Equivalently each group belongs to the corresponding image plus an arbitrary 4-periodic vector.

To check these projected images start with $W$ for the first group, and $W$ augmented by $t_L$ for the others. The four periodic columns have independent check vectors modulo 5 in both cases. Thus coefficients of the group and the periodic term are jointly identifiable at each precision. Eliminate these four columns to get eight checks on the main group and nine on the others. The [check builder](four5.py) verifies the following over the two small moduli.

* No off-grid check column vanishes modulo 5. Thus a nonzero output in such a group costs at least two positions even at higher precision, by dividing a possible singleton by its highest common power of 5.
* The main group has exactly three check columns vanishing modulo 5, at $85,261,517$. Each divided by 5 is nonzero modulo 5, the three resulting lines are distinct, and none matches a primitive column modulo 5. All primitive check columns give distinct lines modulo 25. Hence no combination of one or two positions with at least one unit coefficient can have zero check modulo 25. For two primitive columns this would require unit multiples modulo 25. For one primitive and one divisible column, or two divisible columns, division by 5 would give one of the excluded equalities modulo 5.

The main group is nonzero modulo 5 because the constant coefficient is a unit. At $k\ge2$ it therefore costs at least three positions, leaving no room for a nonzero off-grid group under a budget of four. All off-grid multiplier coefficients vanish modulo $5^k$ by joint identifiability. The original matrix $H$ now acts on the main group. Normalize the coarse polynomial by a unit so its value at 5 is $d$ modulo $5^k$. Apply §2 and undo the scaling at $5^b$. At $k=1$ a total singleton is likewise forced entirely onto the main grid and is impossible by §2. Existence at all the stated weights follows by using the matching coarse solution at $T^b$ and scaling to $d'$.
