# Relation to prior work

Search notes for the 5 December 2026 preprint. Reference numbers follow the paper.

## The published question

[Buchin, Hagedoorn, Li and Rehs, SOFSEM 2025](https://doi.org/10.1007/978-3-031-82670-2_12) study orienteering on restricted graph classes. In the [preprint](https://arxiv.org/abs/2410.12401), see Section 2.2 and the open questions in Section 5. They give single-window full coverage in polynomial time and a PTAS for optimization on directed cycles. Exact optimization is explicitly left open. [Hagedoorn's dissertation](https://doi.org/10.17877/DE290R-26913), especially pp. 93–94, revisits the question.

CycleCut proposes an exact polynomial answer for this graph and model. The paper states the start convention and explains how to handle a compulsory first timestamp of zero. There is no mandatory return, service duration, capacity or online uncertainty.

## Attribution and scope

* The unique missed gap turns a once-only reward over repeated visits into a sum of directed cut costs. Binary graph-cut representations are classical, as discussed by [Kolmogorov and Zabih](https://doi.org/10.1109/TPAMI.2004.1262177). The residual source-side argument also uses standard flow theory.
* Theorem 11 in the Buchin et al. preprint already gives multiple-window coverage hardness with up to three instants. Our reductions adapt their timing blocks. For two instants we account for omitted variable vertices in optimization. For two intervals we split each clause across three vertices whose local alternatives cannot all be served. These refinements are separate from the original single-window question.
* The approximation obstruction transfers [Håstad's MAX-E2-SAT bound](https://johanhastad.se/optimalinap.pdf), Theorem 6.16 in the linked version. The derived ratio is an upper bound on guarantees under P ≠ NP. Tightness is unknown.
* [Fixed-order timing](https://doi.org/10.1002/net.21587) and [colorful interval scheduling](https://arxiv.org/abs/1402.0851) offer other ways to describe parts of the problem. An equivalent prior result might use different terminology. Relevant features to compare are repeated eligible visits, travel between services, and a single reward across visits.

## Search limits

The review used the original paper, dissertation, available citation records, web searches and arXiv searches, including directed-cycle orienteering, time windows, fixed-order scheduling, graph cuts, interval selection and forbidden pairs. Coverage of citing papers and full texts was incomplete. We did not identify a prior exact answer to the same single-window question in the material inspected. This is a provisional literature assessment. Corrections and references to equivalent results are welcome.
