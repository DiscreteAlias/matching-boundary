# Related work and attribution

The problem fixes the edge count and a common degree cap. It asks for the **last edge count** at which a regular graph can tie or beat a graph with a positive underfilled degree in the number of size-$k$ matchings. The two graphs can have different part sizes. The period is that of this extremum after subtraction of the quadratic and linear terms. It is a period in $k$ at fixed degree.

## Matching counts

- Friedland, Krop and Markström, [On the Number of Matchings in Regular Graphs](https://arxiv.org/abs/0801.2256), treat degree sequences consisting of ones and twos and the regular matching problem. Their Theorem 8.1 exhibits the four-cycle contribution to four-matchings in regular bipartite graphs. See also the [degree-two discussion](../../degree-two/docs/prior-art.md).
- Davies, Jenssen and Perkins, [A proof of the upper matching conjecture for large graphs](https://doi.org/10.1016/j.jctb.2021.07.005), give the regular upper extremum for sufficiently large orders divisible by twice the degree. Here a regular competitor is one side of a comparison across two classes, and admissible edge counts may fall outside the complete-block residue.
- Lelarge, [Counting matchings in irregular bipartite graphs and random lifts](https://arxiv.org/abs/1507.04739), gives lower bounds for a given matching size in bipartite graphs. See the [earlier comparison with that bound](../../docs/prior-art.md) and the [second-term discussion](../../linear/docs/prior-art.md).

## Padding the witness

The ambient finite-field graph in [Cages.lean](../proof/Cages.lean) is a Wenger graph. See Cioabă, Lazebnik and Li, [On the spectrum of Wenger graphs](https://doi.org/10.1016/j.jctb.2014.02.008), for the coordinate convention for $W_2(p)$.

In the notation of this proof the edge equations are $y+b=xa$ and $z+c=x^2a$. Send the point to $(x,y,z-xy)$ and the line to $[a,b,c]$. The second incidence equation becomes $(z-xy)+c=xb$, exactly the Wenger equation. The change is invertible. Each fixed value of $x+a$ specifies a perfect matching. Retaining $d$ values selects a $d$-regular subgraph. The Lean proof checks the absence of four- and six-cycles directly. This coordinate identification is explanatory and is outside the exported theorem.

For the application, two distinct primes give component sizes $dp^3$ and $dr^3$ with coprime quotients by $d$. Together with a fixed modified component this supplies witnesses at every sufficiently large admissible edge count. See [Supply.lean](../proof/Supply.lean).

## Scope

The claims to evaluate here are the strict residue cutoff, its attainment by actual graph pairs, and the full characterization of eventual periods. The references give context for the methods and the question. They do not establish a priority claim. The [proof guide](Universal-Period-Audit.pdf) and [verification record](Verification.md) describe what the formalization covers.
