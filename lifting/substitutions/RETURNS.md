# Depths of return matrices in an admissible word

The conclusion here is a necessary condition. The parallel top-level [RETURNS.md](../../RETURNS.md) proves the same sparsity of distinct depths for a hierarchy with a common terminal tile list, via an entropy count. Here we work with legal prefixes and a finite permutation extension. It gives [the examples and theorem in LIMITS.md](LIMITS.md) when paired with a depth estimate. Use the notation and hypotheses of [the uniform smallness lemma](ZOOM.md). All products act on rows on the right. Write $\nu(y,y')=-\log_p\Delta(y,y')$, allowing infinity.

## 1. Word assumptions

Consider right-infinite words $s_n$ on one finite alphabet, substitutions $\tau_n$ chosen from a finite list of nonerasing substitutions, and $s_n=\tau_n(s_{n+1})$. Let $\tau_{n,m}=\tau_n\cdots\tau_{m-1}$ for $m>n$. A fixed coding $\phi$ takes each letter to a nonempty word of positive digits. Suppose $\phi(s_0)$ is not eventually periodic. Each $s_n$ starts in a fixed set of letters $D$. Assume the following.

1. Each $\tau_n(d)$ starts in $D$ for every $d\in D$. For every $b$ there is $L(b)$ such that for $m-n\ge L(b)$ each $\tau_{n,m}(d)$ with $d\in D$ starts with the first $b$ letters of $s_n$.
2. Call a prefix of $s_n$ legal if the next letter is in $D$. Include the empty prefix. For some fixed $b_0$, the legal prefixes of length $\le b_0$ generate the free group on the alphabet at every $n$.

For a fixed primitive substitution $\sigma$ prolongable on $a$ with infinite fixed point $s$, one can always use the following version. List the distinct words $R_i$ from an $a$ up to but excluding the next $a$. There are finitely many, since some $\sigma^k$ sends each letter to a word containing $a$. The coding of $s$ as successive $R_i$ is the new $s_n$ at every level. Take $D$ to be the entire new alphabet. The decomposition of $\sigma(R_i)$ into returns defines the substitution $\tau$ on that alphabet. This is well-defined since $\sigma(a)$ starts with $a$. Each $\sigma^m(R_i)$ starts with $\sigma^m(a)$ so contains arbitrarily long common initial lists of returns as $m\to\infty$. Consecutive prefix quotients recover each letter, giving condition 2. Compose the original digit coding with $i\mapsto R_i$. This construction imposes no extra requirement on the initial row.

## 2. The limiting group and a finite orbit

Let $B_{n,i}$ be the transfer of digit block $\phi\tau_{0,n}(i)$, and put $B_n(V)=\prod_{i\text{ in }V}B_{n,i}$ in reading order. Assume (1) of [ZOOM.md](ZOOM.md) for $\phi(s_0)$ with initial projective row $u$. Put
$$
 S_n=\{B_n(V):V\text{ a legal prefix of }s_n\},\qquad
 R=\bigcap_n\overline{S_n}\subset\mathrm{GL}_2(\mathbb Z_p).
$$
The sets are nested by condition 1. Their limiting set is a compact subgroup. Indeed to realize a product to any precision at level $n$, first realize its second factor by a legal prefix $V$ there. Then at a sufficiently deep level $m$ realize its first factor by a legal prefix $W$. The word $\tau_{n,m}(W)V$ is legal since the letter after $W$ maps to a word starting with $V$ and its next letter. Thus $R$ is closed under products. Nonnegative powers approximate inverses in every finite congruence quotient. By condition 2 every accumulation point of $B_{n,i}$ belongs to $R$. To justify this last inference pass to a subsequence fixing the list of legal prefixes of length $\le b_0$ and the expressions for each letter in these prefixes. Their transfers have limits in $R$ after a further subsequence.

The orbit $E=uR$ is finite. Indeed $E$ is in $E_{A,c}$ by closedness and forward shifts, hence has upper box dimension zero. Any $g\in R$ congruent to the identity modulo $p^2$ must fix $u$. Otherwise, with $d=\nu(u,ug)$, the distance depth from $u$ to $ug^j$ equals $d+v_p(j)$ for every $j\ge1$. This would give $p^h$ classes at depth $d+h$. For the depth formula write $g=I+T$, use Cayley–Hamilton on each $T^i$, and note that its coefficient of $T$ has valuation at least $2(i-1)$ for $i\ge2$. In the binomial expansion the coefficient from $jT$ dominates since $v_p\binom ji\ge v_p(j)-v_p(i)$. The identity congruence subgroup has finite index, proving the assertion. This is the return-group mechanism in [Peronvuo, Lemma 3 and Corollary 4](https://hexagonmath.org/pdf/2612.10101v1#page=2).

Every member of $E$ is admissible for the **same** word $\phi(s_0)$. Indeed legal prefixes at ever deeper levels are followed by words with arbitrarily long common initial segments by condition 1. Apply closedness at each fixed prefix length. In particular no member is rational or quadratic by the simultaneous approximation argument in [ZOOM.md](ZOOM.md).

Choose $d_0\ge2$ large enough to separate $E$ modulo $p^{d_0}$. At all sufficiently late levels, every $B_{n,i}$ agrees modulo $p^{d_0}$ with some member of $R$, and thus acts on the distinguished balls around $E$ by a well-defined permutation $\pi_{n,i}\in G$, where $G$ is the image of $R$ on $E$. Write these permutations on the right. Their generated group is all of $G$, since $\overline{S_n}$ contains $R$. Define
$$
 \delta_n=\min_{i,\,y\in E}\nu(yB_{n,i},y\pi_{n,i}).
\tag{1}
$$
These depths tend to infinity by compactness. They are nondecreasing since substitutions take products of isometries. They are finite since otherwise some positive power of a nonempty digit block would fix a nonquadratic line. Such an integral matrix is nonscalar and its eigenlines have degree at most two.

## 3. Branching at the first differing digit

**Lemma.** There is a constant $b$ such that at every sufficiently late level $n$ and for every $y\in E$, two legal prefixes of length $\le b$ send $y$ into the same ball of depth $\delta_n$ about a member of $E$ but to distinct classes at depth $\delta_n+1$.

**Proof.** First record a finite group fact. For a word system satisfying conditions 1 and 2 with letter labels in a fixed finite group evolving by substitution products, the sets of legal prefix labels are decreasing. Their intersection is a subgroup by the concatenation proof above. If the groups generated by all letter labels are constant $G$ at every level, then the intersection is $G$. Indeed the prefix-label sets eventually stabilize, and condition 2 then puts all the generators in the intersection. This argument also applies to any limit of forward translates of the word system and labels. Conditions 1 and 2 pass to limits by their uniform finite bounds.

Suppose the lemma fails, so for arbitrarily large $n$ the needed lengths for some fixed $y$ tend to infinity. At such a level put $d=\delta_n$. Each letter at any level $m\ge n$ permutes the depth-$d+1$ classes inside the depth-$d$ balls about $E$. Identify these with $E\times\mathbb F_p$, using label $0$ for the class containing the actual point and making the other choices arbitrarily but consistently for this starting level $n$. These permutation labels evolve by products and project onto the permutations already defined on $E$.

At every $m\ge n$ the generated permutation group contains, for each $g\in G$, a lift sending **all** $(v,0)$ to $(vg,0)$. To see this, use a deeper level with $\delta>d$. Its letter labels act on the zero labels without an error and still generate $G$. They are products of the level-$m$ labels.

Pass to a limit of the forward translates based at the selected $n$, including these finite permutation labels. At each relative level the generated group still contains the indicated lifts. In the limiting system the generated groups decrease and eventually stabilize. Apply the finite group fact from the stabilization level onward. Thus at any sufficiently deep relative level, for any $g\in G$, some legal prefix realizes a lift of $g$ with zero error on the zero labels.

At relative level zero, at least one letter moves some zero label off the zero labels by the definition of $\delta_n$. Hence some legal prefix $V$ does this to a point $(v,0)$ by condition 2, since the permutations preserving the zero set form a group. Start instead at the required $(y,0)$. At a sufficiently deep relative level precede $V$ with a legal prefix taking $(y,0)$ to $(v,0)$, using transitivity and a zero-error lift. The expanded prefix may be followed by $V$ and its next letter by condition 1. The result ends at $(v',t)$ with $t\ne0$. Another deep legal prefix takes $(y,0)$ to $(v',0)$. These two finite prefixes give the required pair in the limiting system. Both persist in the approximating systems, contradicting the choice of $n$. This proves the lemma.

## 4. What growth is necessary

Let $L=L(b+1)$, increased to be at least 1. Choose levels
$n_1<\dots<n_j$ with successive gaps at least $L$ and with strictly increasing $\delta_{n_i}$. At the largest selected level start from $u$. Choose either prefix in the lemma, and recurse at the next smaller level starting at the target point of $E$ common to the two choices. The prefixes concatenate, in decreasing order of levels, into legal prefixes after applying the intervening substitutions. This uses condition 1 and the extra letter in $b+1$. The endpoint in $E$ chosen at each step is independent of the binary choices.

For two different choice strings consider the **smallest** level where they differ. The errors from all larger levels are invisible at its first differing digit. At that level the two words separate by the lemma. All lower-level choices are the same and preserve distance. Hence there are $2^j$ different classes at depth $\delta_{n_j}+1$ inside a single ball of depth $\delta_{n_1}$. They are admissible since they are actual prefix translates.

By [the uniform smallness lemma](ZOOM.md), for every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that
$$
 j\le C_\varepsilon+\varepsilon(\delta_{n_j}-\delta_{n_1}).
\tag{2}
$$
In particular the number of **distinct** depths in any interval of $k$ consecutive integers is $o(k)$ uniformly in its starting point. Select one level per depth and then take every $L$-th selected level to see this. Since the depths are unbounded, (2) rules out eventually bounded jumps, including a fixed bound on $\delta_{n+1}-\delta_n$ at all sufficiently large $n$. In this last application ordinary upper box dimension zero would suffice.

For stationary substitutions there is a stronger time statement. The length of each plateau of $\delta_n$ is bounded uniformly. At the start of a plateau keep the letter permutations on $E\times\mathbb F_p$ used in the lemma. They evolve by a fixed map on a finite set, with the plateau ending when every letter preserves the zero labels. This happens since $\delta_n\to\infty$, so the first such time is bounded by the number of states. As a result
$$
 \lim_{h\to\infty}\inf_{n\ge n_0}\frac{\delta_{n+h}-\delta_n}{h}=+\infty
$$
for a sufficiently late $n_0$.
