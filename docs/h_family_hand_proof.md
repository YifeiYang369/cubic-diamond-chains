# A case-based proof of the bad-vertex bound for H(k)

## Status and attribution

This note derives the claim from Lemmas 12–15 of Knor, Sedlar and Škrekovski, [Counterexamples to two conjectures on (1,2)-domination in cubic graphs](https://arxiv.org/html/2608.17851). Their Definition 5 fixes all vertex names and their Section 3 provides the P/Q/R interface states. This is a proof draft requiring independent review. It uses the published state lemmas and is not a claim that the result is independent of, or not implicit in, that paper.

## Claim

For every k ≥ 1, among induced 2-regular vertex sets S of H(k) with some v outside S satisfying N(v) ⊆ S, the maximum size is 2k + 9. Therefore, using the paper's c_ind(H(k)) = 2k + 10, no maximum set has such a vertex. Call such a vertex *bad*.

## Published prefix facts

Write p_j = u^j_{k+1} for the three junction vertices at the ends of the strands. The two junction triangles are {p_1,p_2,v_1} and {p_3,v_2,v_3}. The first cap has a_1,a_2 and u^j_0; the last cap has b_1,b_2 and z_j, with edges v_j z_j. Let τ count the 11 junction and last-cap vertices. The paper's Lemmas 12–14 give, for every induced 2-regular set S,

|S| ≤ 2k + ψ(s_k) + τ,

where the strand interface state s_k is one of P, Q, R, with ψ(P)=2, ψ(Q)=3 and ψ(R)=4. At P none of u^1_k,u^2_k,u^3_k is selected. At Q exactly two are selected and their successors p_j are both selected. At R exactly two are selected and their successors are both unselected. In particular, if two specified u^j_k are selected, their successors are either both selected or both unselected.

The paper also gives the transitions P→P, P→Q, Q→Q, Q→R, R→P. In the two transitions in which m_i is selected, P→Q starts with all three preceding strand vertices unselected, while Q→R preserves the same selected pair. At the first cap, if both a_1,a_2 are selected, exactly two u^j_0 are selected and the initial state is R.

For the final cap, the number of selected z_j is either 0 or 2. If exactly one b vertex is selected, each selected z_j requires its predecessor v_j to be selected. If both b vertices are selected, exactly two z_j are selected and their predecessors are unselected. This follows directly from their degrees, and is observation (C2) in the paper.

## Location of a bad vertex

There is no bad vertex in the first cap or any claw layer. A cap vertex a_j cannot be bad: at most two u^j_0 are selected. If u^j_0 were bad, both a vertices and u^j_1 would be selected. Both a vertices force state R at layer 0; its only transition is R→P, so all u^j_1 are unselected. A claw centre m_i cannot be bad because the state at layer i has at most two selected strand vertices. If a strand vertex u^j_i (1 ≤ i ≤ k) were bad, m_i and u^j_{i-1} would be selected. Since m_i is selected, its two other strand neighbours are selected, and its transition is P→Q or Q→R. In both cases the missing strand j was unselected at the preceding interface, contradicting u^j_{i-1} ∈ S. This also covers i=k, regardless of the tail.

In the tail, b_1,b_2 cannot be bad because at most two z vertices are selected. Neither p_1 nor p_2 can be bad: if p_1 were bad, p_2, v_1 and u^1_k would be selected. Since p_2 is selected and p_1 is not, p_2 also needs u^2_k selected. The two selected preceding strands have successors either both selected or both unselected, contradicting p_1 ∉ S and p_2 ∈ S. The argument for p_2 is symmetric.

Neither v_2 nor v_3 can be bad. If v_2 were bad, p_3, v_3 and z_2 would be selected. Since p_3 and v_3 are selected in their triangle, v_3 also needs z_3 selected. The selected z_2 has unselected predecessor v_2, so both b vertices must be selected. Then selected z_3 already has its two b neighbours and cannot have v_3 selected. The case v_3 is symmetric.

Neither z_2 nor z_3 can be bad. If z_2 were bad, v_2 and both b vertices would be selected. The two b vertices then force z_1,z_3 selected and their predecessors v_1,v_3 unselected. But v_2 is selected, z_2 is unselected and v_3 is unselected, leaving v_2 at most one selected neighbour. The z_3 case is symmetric. Thus a bad vertex can only be p_3, v_1 or z_1.

## Three tail cases

**p_3 is bad.** Then u^3_k,v_2,v_3 are selected. Selected v_2,v_3 need z_2,z_3 respectively. Hence exactly one b vertex is selected, and z_1 is not selected. Since u^3_k is selected but p_3 is not, the interface state is R. Its other selected strand forces its successor p_j (j=1 or 2) to be unselected. The other vertex of {p_1,p_2} has an unselected predecessor and cannot be selected unless both its triangle neighbours are selected, one of which is that unselected p_j. Thus p_1,p_2 are unselected, and v_1 is also unselected because z_1 is unselected. The tail has exactly five selected vertices: v_2,v_3,z_2,z_3 and one b. Consequently ψ(R)+τ=4+5=9.

**v_1 is bad.** Then p_1,p_2,z_1 are selected. Both preceding strands u^1_k,u^2_k must be selected, so the state is Q and u^3_k is unselected. Since z_1 is selected while v_1 is not, both b vertices are selected. Exactly one of z_2,z_3 is selected, and its predecessor is unselected. If p_3 were selected, its preceding strand is unselected, so it would need both v_2,v_3 selected, contradicting the unselected predecessor. Thus p_3 is unselected. If either v_2 or v_3 were selected, both would have to be selected and would need both z_2,z_3 selected, a contradiction. The tail therefore has exactly six selected vertices: p_1,p_2,z_1, one of z_2,z_3, and b_1,b_2. Consequently ψ(Q)+τ=3+6=9.

**z_1 is bad.** Then v_1,b_1,b_2 are selected. Both b vertices force z_2,z_3 selected and v_2,v_3 unselected. Since z_1 is unselected, v_1 needs p_1,p_2 selected; these already have both triangle neighbours selected, so u^1_k,u^2_k are unselected. The interface cannot be Q or R, as each has two selected strands, and therefore is P. Also p_3 is unselected because v_2,v_3 are unselected. The tail has exactly seven selected vertices: p_1,p_2,v_1,z_2,z_3,b_1,b_2. Consequently ψ(P)+τ=2+7=9.

In every case the published prefix inequality gives |S| ≤ 2k+9.

## Attaining construction

Let S consist of a_1; all u^1_i,u^2_i for 0 ≤ i ≤ k+1; and z_1,z_2,b_1,b_2. The selected vertices induce the union of a cycle through a_1 and the two strands and a 4-cycle on z_1,z_2,b_1,b_2. There are no edges between these two selected components, because v_1 and v_2 are not selected. Thus S is induced 2-regular, has 2k+9 vertices, and v_1 is bad, since its neighbours p_1,p_2,z_1 all lie in S. This attains the upper bound.

## Validation limits

The proof depends on the paper's P/Q/R lemmas and on the correctness of the case analysis above. The separate frontier and blockwise programs provide a cross-check, not a substitute for an independent mathematical reading or comprehensive novelty search. No claim about general cubic graphs follows from this family-specific result.
