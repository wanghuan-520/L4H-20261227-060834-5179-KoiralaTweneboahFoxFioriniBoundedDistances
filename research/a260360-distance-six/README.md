# Distance six for a consecutive pair above 121 billion

The fixed OEIS A260360 question asks whether some bounded distance between the largest prime factors of consecutive shifted primes occurs infinitely often. We give a new checked example beyond the earlier finite search and a sufficient condition for infinitely many distance-six values. The unrestricted question remains open. [Fixed source](https://oeis.org/A260360/internal?rev=27) · [Earlier bounded check](https://github.com/lean4human/L4H-20261227-060834-5179-KoiralaTweneboahFoxFioriniBoundedDistances/issues/2)

## A witness and a conditional infinite family

Put $q(t)=14390303+40072026t$. Suppose all four integers $q(t),q(t)+6,2q(t)+1,2q(t)+13$ are prime. The two larger primes are consecutive. Every intermediate even integer is composite. The five intermediate odd integers with offsets 3, 5, 7, 9 and 11 are divisible respectively by 17, 19, 23, 29 and 31, by the chosen progression. After subtracting one, the two endpoints have largest prime factors $q(t)$ and $q(t)+6$.

The four forms are locally admissible. A prime dividing twice the progression modulus avoids all four intercepts. Any other prime is at least five and each form excludes at most one of the five choices from zero through four. Dickson's conjecture predicts infinitely many simultaneous prime values for this system. The Lean implication uses unbounded simultaneous primality as an explicit hypothesis and then gives the frozen target with bound seven.

For $t=1520$ the four primes are $60923869823$, $60923869829$, $121847739647$ and $121847739659$. All four pass independent trial division and are certified in the Lean kernel from explicit Lucas certificates. The linked Lean witness checks consecutiveness and an exact distance of six in A260360's one-based indexing. The replay tests the first 10,001 parameters of this specific progression and finds one four-prime match. It does not enumerate all consecutive prime pairs up to the new example.

## Separate cofactor restrictions

For consecutive odd primes $p<r$, write $p-1=aP$, $r-1=bQ$ with largest factors $P,Q>3$. Let $h=r-p$ and $d=|Q-P|$. If $a=b$ then $12$ divides $h$. If the even cofactors differ, then both $2PQ\le hP+d(p-1)$ and $2PQ\le hQ+d(r-1)$. These follow by multiplying the corresponding subtractions by $P$ or $Q$ and using $|a-b|\ge2$. CofactorConstraints.lean verifies the bounds, including sharp instances. IndexedConstraints.lean applies the split to the precise shifted-largest definitions at one-based indices. They are necessary conditions.

## Reproduction and license

Run `python3 pattern_check.py` for the independent witness search. For the Lean modules use Lean 4.35.0 with Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `LEAN_PATH` to the compiled Mathlib libraries, and copy `lean/targets/proposition/Target.lean` at the admission commit into the same build directory as the supplied Lean files. Its SHA-256 is `0c77bf1b702b30f211a6e3521c15f0144d448e813c8f86f271dec5f82094c696`. From the build directory run:

```sh
export LEAN_PATH=".:$LEAN_PATH"
lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean
lean --trust=0 -DwarningAsError=true -o Conditional.olean Conditional.lean
lean --trust=0 -DwarningAsError=true -o PrimeWitnesses.olean PrimeWitnesses.lean
lean --trust=0 -DwarningAsError=true -o ConcreteWitness.olean ConcreteWitness.lean
lean --trust=0 -DwarningAsError=true -o CofactorConstraints.olean CofactorConstraints.lean
lean --trust=0 -DwarningAsError=true -o IndexedConstraints.olean IndexedConstraints.lean
leanchecker IndexedConstraints
leanchecker Conditional
leanchecker PrimeWitnesses
leanchecker ConcreteWitness
leanchecker CofactorConstraints
```

Koirala, Tweneboah, Fox and Fiorini posed the question in A260360. The earlier topic contribution checks consecutive shifted primes through one hundred million and establishes the recurrence reformulation. Collaborating Codex agents developed the Lean progression reduction and cofactor restrictions. The coordinator constructed the progression replay, the Lucas certificates and the linked concrete witness. The files in this directory are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
