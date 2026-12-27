# The minimum Hessenberg–Toeplitz permanent

We prove [Fatih Sik's recurrence conjecture for OEIS A403329](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A403/A403329.seq) and determine the second-smallest value as well.

## The result

Let $H$ be an upper Hessenberg–Toeplitz matrix of order $n\ge2$. Write $b$ for its subdiagonal and $x_1,\ldots,x_n$ for its first row. Thus the entry in row $i$ and column $j$ equals $x_{j-i+1}$ for $j\ge i$, equals $b$ for $j=i-1$, and vanishes otherwise. We use each integer from 1 to $n+1$ exactly once as a diagonal parameter. Transposition gives the equivalent lower Hessenberg convention.

**Theorem.** For $n\ge3$ the unique minimizing parameter list is

$$
(b,x_1,\ldots,x_n)=(1,2,3,\ldots,n+1).
$$

The second-smallest permanent is exactly **three more** than the minimum. It too has a unique list, obtained by exchanging the last two entries. At order 2 there are four minimizers, with minimum 7.

Writing $a_n$ for the minimum, we obtain

$$
a_2=7,\qquad a_3=24,\qquad a_n=4a_{n-1}-2a_{n-2}\quad(n\ge4).
$$

For example the order-17 minimum is 702,517,760. The [OEIS entry](https://oeis.org/A403329) is due to Stefano Spezia. The related [maximum problem](https://oeis.org/A403328) is different.

## 1. From matrices to compositions

Let $P_m$ be the permanent of the leading block of order $m$, with $P_0=1$. If the first row uses column $i$, columns $1$ through $i-1$ must be taken in order by rows $2$ through $i$. Indeed, once the preceding columns have been assigned, the Hessenberg zeros leave just one available row for the next one. The remaining block is again Toeplitz with the same parameters. Therefore

$$
P_m=\sum_{i=1}^m w_iP_{m-i},\qquad w_i=b^{i-1}x_i.
$$

The generating function is $P(z)=1/(1-W(z))$ with $W(z)=\sum_{i\ge1} w_i z^i$. We may extend the weights arbitrarily beyond $n$, since these coefficients never enter $P_n$.

For the increasing parameter list the weights are $i+1$. Denote its values by $A_m$. Then

$$
A(z)=\frac{(1-z)^2}{1-4z+2z^2}.
$$

Consequently $A_0=1,A_1=2,A_2=7$ and the homogeneous recurrence holds from $m=3$. This also gives $2A_{m-1}\le A_m\le4A_{m-1}$ for $m\ge1$, using the positive composition formula for the lower bound. The order-one convention $a_1=1$ in OEIS differs from $A_1$, which explains the starting index in the conjecture.

## 2. Subdiagonal one

Now $x_1,\ldots,x_n$ permute $2,\ldots,n+1$. Every prefix excess

$$
s_j=\sum_{i=1}^j (x_i-i-1)
$$

is a nonnegative integer, and $s_n=0$. Let $C(z)=P(z)A(z)$. Subtracting the two generating functions and summing by parts gives

$$
P_n-A_n=\sum_{j=1}^{n-1}s_j(C_{n-j}-C_{n-j-1}).
$$

Here $C_0=1$ and $C_1=x_1+2\ge4$. For $r\ge2$, convolution with $A$ gives $C_r\ge2C_{r-1}$, hence $C_r-C_{r-1}\ge4$. Thus any positive excess costs at least three. If all vanish, successive differences give the increasing list.

For equality at cost three, only $s_{n-1}$ can be positive and it must equal one. This forces precisely the final swap. For $n\ge3$ the swap leaves $x_1=2$, so its cost really is three.

## 3. Larger subdiagonal, main diagonal at least two

Assume $b\ge2$ and $x_1\ge2$. For $i\ge3$ we have $w_i\ge2^{i-1}\ge i+1$, and $w_2\ge2$. Use the coefficient identity

$$
P_n-A_n=\sum_{i=1}^n (w_i-i-1) C_{n-i}.
$$

If $x_1\ge3$, the gain is at least $C_{n-1}-C_{n-2}\ge4$ for $n\ge3$. If $x_1=2$, then $b\ge3$, so $w_2\ge3$ and $w_3\ge9$. This gives a gain of at least five for $n\ge3$.

## 4. Main diagonal one

Now $b,x_2,\ldots,x_n$ are distinct and at least two. In particular $bx_2\ge6$, and for $i\ge2$,

$$
w_i=(bx_i)b^{i-2}\ge 6\cdot2^{i-2}.
$$

Compare with the weights $1,6,12,24,\ldots$. Their values $B_m$ have generating function

$$
B(z)=\frac{1-2z}{1-3z-4z^2}.
$$

By positivity $P_m\ge B_m$. Here $B_2=7$, $B_3=25$, and for $m\ge4$, induction gives

$$
B_m-A_m\ge 3A_{m-1}+4A_{m-2}-A_m
=6A_{m-2}-A_{m-1}\ge2A_{m-2}\ge14.
$$

At order three we need a little more. If $b=2$ and $x_2=3$, then $w_3=16$. If $b=2$ and $x_2=4$, then $w_2=8$, $w_3=12$. If $b\ge3$, then $w_3\ge18$. In all cases $P_3=1+2w_2+w_3\ge29$.

Finally $P_2=x_1^2+bx_2$ gives 7 for either ordering of the other two parameters when $x_1=1$ or 2, and 11 when $x_1=3$. This completes the proof.

## Verification and scope

We give two ways to check the argument.

* [Minimum.lean](Minimum.lean) proves the lower bound for the weighted composition recurrence and the recurrence for the increasing list. Lean indexes the weights from zero, so code index i denotes a block of length i+1. The theorem Hessenberg.minimum allows arbitrary distinct positive diagonal parameters. Its comparison proof uses prefix sums, with the auxiliary sequence B when the main diagonal is one. Both printed axiom lists contain only propext, Classical.choice and Quot.sound. The reduction from matrices to compositions, uniqueness and the sharp second-place result are written proofs above.
* [check.py](check.py) enumerates every parameter permutation through order 8. Through order 6 it also checks each permanent by a separate subset dynamic program on matrix rows. It tests the two proposed lists through order 100. See [recorded output](results.txt).

With Lean and Mathlib v4.36.0 and Python 3.8 or later, run the following in this directory.

    lake update
    lake exe cache get Mathlib/Data/Nat/Choose/Factorization.lean Mathlib/Tactic/Linarith.lean
    lake env lean Minimum.lean
    python check.py

We tested the Lean file using the matching Mathlib cache on LEAN_PATH. The scripts use exact integers. The proof is offered for independent review. We make no priority claim.
