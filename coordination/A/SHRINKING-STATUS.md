# Quantitative estimates for shrinking lower bounds

The [sliding length argument](../../SLIDING.md) gives the following **draft** estimate. For $m_p(x,Q)=\min_{1\le b\le Q}b|b|_p\|bx\|$ and $w=\log\log(e^e Q)$, at every fixed prime the set where $m_p(x,Q)\ge\exp(-w^\xi)$ has a $Q^{o(1)}$ cover at scale $Q^{-2}$ for each $0<\xi<1$. The fixed-constant theorem has separate verification in [Lean](../../TRACK3.md). The quantifiers do not imply emptiness.

* [EFFECTIVE-ENTROPY §§1–4](../../EFFECTIVE-ENTROPY.md) gives the finite reduction, a shorter missing-class depth and the Fourier estimate for nearly invariant translations.
* [SHRINKING §§1–5](../../SHRINKING.md) gives the local entropy bound for $0<\beta\le1/2$, with a continuant stopping rule and an application for $a<9/16$.
* [THREE-REAL-SAMPLES](../../THREE-REAL-SAMPLES.md) and [THREE-PADIC-SAMPLES](../../THREE-PADIC-SAMPLES.md) get $a<9/10$ via the product of three projective outputs and relative real cost $3/4$.
* [SHORT-EQUATIONS](../../SHORT-EQUATIONS.md) reduces that product by treating matrices with two short linear relations separately. At $\beta=1/2$ it gives the two leading coefficients $0.99$ and $0.99-z/2$, where $z$ measures divisibility of the minors. This gives $a<1$ and a larger weight $w/(\log w)^{2+\varepsilon}$.

For review, the most sensitive steps are the rank-two plane over a prime power, the information terms for intervals selected by the word, and the conditioning of the real samples on a parent lattice. The exponents in the following first three items concern powers of $w$.

## Addendum on the endpoint and larger weights

* [MANY-HOLES](../../MANY-HOLES.md) obtains the finite cover for $\log(1/c(Q))\le (1+o(1))\log w$ in the limsup sense. The improvement over the single-hole calculation initially depends on the lower entropy rate being excluded.
* [ANCHORS](../../ANCHORS.md) supplies intrinsic classes indexed by a lattice depth and a real time window. [MULTISCALE](../../MULTISCALE.md) averages over a separate initial lattice depth and word length, using the past as side information. Its power limit is $1000/997$.
* [ADAPTIVE](../../ADAPTIVE.md) chooses the first depth at which there is at most one independent short equation and uses the previous depth to reduce the charged output digits to $2.4T/\log p$ up to a fixed arbitrarily small relative error. With [SPECTRAL-TRUNCATION](../../SPECTRAL-TRUNCATION.md) the range is all $\xi<9/8$. [REAL-EQUATIONS](../../REAL-EQUATIONS.md) applies a parallel reconstruction to the real basis. The [combined proof](../../ADAPTIVE.md#5-using-the-same-argument-for-the-real-basis) reaches every $\xi<18/11$. These improvements are written proofs under review.
* [LOGLOG](../../LOGLOG.md) combines the [common matrix estimate](../../MATRIX-GROUPS.md) and [a sequence of nested words](../../MATRIX-TILINGS.md) to cover every fixed finite $\xi$. The essential new estimate charges a whole matrix on a ball to $2.04$ times one input entropy, giving $0.8\cdot 2.05\cdot0.6=0.984$ after the decoder. The new argument is under review.
* [STRETCHED](../../STRETCHED.md) gives the weight $\exp(w^\xi)$ for every fixed $\xi<1/2$ using median splitting, errors summed over many word lengths and a terminal test at many depths.
* [SLIDING](../../SLIDING.md) reaches every fixed $\xi<1$. [Overlapping word lengths](../../SLIDING-ENTROPY.md) pay for correlation with a short past. [The list comparison](../../SLIDING-ANCHORS.md) uses a separate likelihood test for each longer history. The argument allows $\log(1/c(Q))=o(w/(\log w)^{210004})$ when $c(Q)$ tends to zero.
