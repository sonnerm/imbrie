import imbrie.I1RPPass

/-! # I1RPRun · State hypotheses for Lemma RL along the formal run with (f3) (stage P-3)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-3.

* `NearInv P Y` (the `K`-free hypotheses of P-2: `SelFin`, `Book`, `Σ_q ⊆ B_q`), `NearOK.of`;
* `PosDiam r Y`: every positive atom of `Y` has its support inside an interval of `r + 1` sites;
  `posClos_of_diam`;
* `selFin_of_gf`, `nearInv_of_ginv`: the state hypotheses hold wherever `GradedFinite` / `PW.GInv` holds. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPRun

open ImbrieModel PX PX.PW I1RPPass

variable {L : ℕ}

/-! ## The hypotheses on states -/

/-- **The `K`-free hypotheses of P-2 on one state.** -/
structure NearInv (P : Params) (Y : GState L) : Prop where
  selFin : I1RPAcc.SelFin P Y
  book : I1RPShell.Book Y
  bb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base

theorem NearOK.of {P : Params} {K K' : Finset (Fin L)} {Y : GState L} (h : NearInv P Y)
    (hc : I1RPShell.PosClos K K' Y) : NearOK P K K' Y :=
  ⟨h.selFin, h.book, hc, h.bb⟩

/-- **Positive atoms of diameter at most `r`**: the support of every positive atom lies in an interval of
`r + 1` sites. -/
def PosDiam (r : ℕ) (Y : GState L) : Prop :=
  ∀ j, (Y.st.atom j).IsPos → ∀ x ∈ I1RLDefs.aSupp Y j, ∀ y ∈ I1RLDefs.aSupp Y j, y.val ≤ x.val + r

theorem posClos_of_diam {r : ℕ} {K K' : Finset (Fin L)} {Y : GState L} (hd : PosDiam r Y)
    (hK : ∀ x ∈ K, ∀ y : Fin L, y.val ≤ x.val + r → x.val ≤ y.val + r → y ∈ K') :
    I1RPShell.PosClos K K' Y := by
  intro j hp ⟨x, hx⟩ y hy
  rw [Finset.mem_inter] at hx
  have hxs : x ∈ I1RLDefs.aSupp Y j := Finset.mem_union_left _ hx.1
  exact hK x hx.2 y (hd j hp x hxs y hy) (hd j hp y hy x hxs)

/-! ## Where the state hypotheses hold -/

/-- The selected set is finite on graded-finite states. -/
theorem selFin_of_gf {P : Params} {Y : GState L} (h : Y.st.GradedFinite) : I1RPAcc.SelFin P Y := by
  have hs : Weak.selSet P Y.st ⊆ ⋃ p ∈ (Finset.range (P.b Y.st.k) : Set ℕ),
      {i | (Y.st.ord.entry i).grade = p} := by
    intro i hi
    simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio]
    exact ⟨_, hi.2, rfl⟩
  exact (Set.Finite.biUnion (Finset.range _).finite_toSet fun p _ => h p).subset hs

/-- **`NearInv` holds wherever the run invariant `GInv` holds.** -/
theorem nearInv_of_ginv {P : Params} {ω : Disorder} {o : ℤ} {Y : GState L} (h : GInv P ω o Y) :
    NearInv P Y where
  selFin := selFin_of_gf h.gf
  book :=
    ⟨fun i => (h.wf.j2.ord i).2.2, fun i => (h.wf.j2.ord i).2.1,
      fun j ⟨p, x, α, I0, hk⟩ => (h.wf.j2.pos j p x α I0 hk).2.2.1⟩
  bb q := (h.wf.j0.pend q).2.2.2

end I1RPRun
