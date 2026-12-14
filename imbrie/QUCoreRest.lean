import imbrie.QCDesc
import imbrie.QCPair
import imbrie.QUCoreRow
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun

/-! # QUCoreRest · earlier cores: what the remainder reads, and the radial statement that replaces the sizes

Round of 2026-12-08 00:25, worker `QUCore`, block C3 (`UP_BRIEF2.md`). Log: `QU_CORE_log.md` §8.

For a core born at a clock `k < jOf − 1` the remainder `Fe − Λ` is the read of the other atoms of the row's
state (`QUCore.feR_sub_lam_core`). Here its structure is made exact, on the definitions, for any provider run:

* `HighPos X m j` (a positive atom of grade `≥ m`), `Tri X m u v` (every atom is blind to the labels, or a
  positive atom of grade `≥ m`, or a table). **`tri_cpassC`**: a completed pass keeps `Tri … m` when
  `m ≤ a_K` (`K` the PX clock): its new atoms are promoted selected ordinary records, of grade `≥ a_K`
  (`QCDesc.res_grade_bounds`); **`tri_outStR`**: a strong step keeps it (unassigned atoms verbatim, new atoms
  are tables); **`tri_base`**: right after the step of the core it holds for EVERY `m`, when the post-pass
  state satisfies `AtomSupp` and the labels agree off the core's block (`unassigned_blind`). `clock_runR`,
  **`tri_runR`**, **`tri_row`**: at the row's clock, every atom of the copy's state is blind, a table, or a
  positive atom of grade `≥ a_{K₁}`, `K₁` the PX clock right after the core's birth (so `a_{K₁} > m_B`).
* `highPos X m u v` (the read of the positive atoms of grade `≥ m`), **`rest_eq_highPos`**: under `Tri` and the
  named claim `QCDesc.OtherTablesBlind` (every table other than the core's is blind), the read of the other
  atoms IS `highPos`. `abs_highPos_le`: `|highPos| ≤ 2 Σ ‖op‖` over those atoms; `abs_highPos_le_J6`: `≤ Σ 2 α_j Γ^{p_j}` under
  (J6) (the SIZE, not a two-point modulus).
* **`feR_sub_lam_highPos`**: `FeR − lamD = highPos (row state) a_{K₁}` for a core written canonically at a
  clock `k < jOf`, under (BS) at its step, the support of its birth matrix, `AtomSupp` of the post-pass state
  of clock `k`, the labels equal off the block, `hlast`, monotone schedule, and `OtherTablesBlind` at the
  row's state.
* **The statement that replaces "sizes on paper"**: `HighPosRad` (two-point radial modulus `β` of
  `x ↦ highPos (row state at x)` on a domain `D`, asked only at pairs `x`, `dil S u x` of `D`), and
  **`coreRowRad_of_highPos`**: an M4 block on `D` with `eigΛ = lamD`, `Fx = FeR` on `D`, the identity above
  on `D`, `HighPosRad` with `Σ_{c∈S} β_c ≤ ε^{κ_B m}/5` give `QCPair.CoreRowRad F γ e n D Fx`. Provider family,
  table modes, core, rates and domain are parameters; nothing is integrated along a segment.
* `rad_of_productFrames_guard`: `QCRad.rad_of_productFrames` with the endpoint bound asked only where the
  weight is nonzero (so with `J = 0` no endpoint statement is needed; `QCRad.coreRowRad_of_psi` asks it for
  every frozen birth, which an exact row cannot supply).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUCore
open QPT1Price QPRLT1 QPDR ImbrieModel.SLPolar QUO2aRun I1OpStep
  I1OpRun I1WRun

/-! ## 1. The radial root with the endpoint bound asked only where the weight is nonzero -/

section Root
variable {κ ι Fm : Type*} [Dist Fm] [DecidableEq κ]

/-- **`QCRad.rad_of_productFrames` with a guarded endpoint hypothesis.** -/
theorem rad_of_productFrames_guard (S : Finset κ) (D : Set (κ → ℝ)) (g : (κ → ℝ) → ℝ)
    (I : Finset ι) (Ψ : (κ → ℝ) → (ι → Fm) → ℝ) (π : (κ → ℝ) → (κ → ℝ) → ι → Fm)
    (J : ι → (κ → ℝ) → ℝ) (Me : ι → (κ → ℝ) → κ → ℝ) (N : ι → κ → ℝ) (βF β : κ → ℝ)
    (hJ0 : ∀ b ∈ I, ∀ y ∈ D, 0 ≤ J b y)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, J b y * Me b y c ≤ N b c)
    (hgy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      g (dil S u x) = Ψ (dil S u x) (π x (dil S u x)))
    (hgx : ∀ x ∈ D, g x = Ψ x (π x x))
    (hfro : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |Ψ (dil S u x) (π x x) - Ψ x (π x x)| ≤ (∑ c ∈ S, βF c * |x c|) * |u - 1|)
    (hsens : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |Ψ (dil S u x) (π x (dil S u x)) - Ψ (dil S u x) (π x x)| ≤
        ∑ b ∈ I, J b (dil S u x) * dist (π x (dil S u x) b) (π x x b))
    (hend : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ b ∈ I, J b (dil S u x) ≠ 0 →
      dist (π x (dil S u x) b) (π x x b) ≤ (∑ c ∈ S, Me b (dil S u x) c * |x c|) * |u - 1|)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β c) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |g (dil S u x) - g x| ≤ (∑ c ∈ S, β c * |x c|) * |u - 1| := by
  intro x hx u hu hux
  have hterm : ∀ b ∈ I, J b (dil S u x) * dist (π x (dil S u x) b) (π x x b) ≤
      (∑ c ∈ S, N b c * |x c|) * |u - 1| := by
    intro b hb
    by_cases hJ : J b (dil S u x) = 0
    · rw [hJ, zero_mul]
      refine mul_nonneg (Finset.sum_nonneg fun c hc => mul_nonneg ?_ (abs_nonneg _)) (abs_nonneg _)
      have h0 := hprod b hb _ hux c hc
      rw [hJ, zero_mul] at h0
      exact h0
    · have h1 := hend x hx u hu hux b hb hJ
      have h2 : J b (dil S u x) * ((∑ c ∈ S, Me b (dil S u x) c * |x c|) * |u - 1|) =
          (∑ c ∈ S, J b (dil S u x) * Me b (dil S u x) c * |x c|) * |u - 1| := by
        rw [← mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun c _ => by ring
      calc J b (dil S u x) * dist (π x (dil S u x) b) (π x x b)
          ≤ J b (dil S u x) * ((∑ c ∈ S, Me b (dil S u x) c * |x c|) * |u - 1|) :=
            mul_le_mul_of_nonneg_left h1 (hJ0 b hb _ hux)
        _ = (∑ c ∈ S, J b (dil S u x) * Me b (dil S u x) c * |x c|) * |u - 1| := h2
        _ ≤ (∑ c ∈ S, N b c * |x c|) * |u - 1| :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum fun c hc =>
                mul_le_mul_of_nonneg_right (hprod b hb _ hux c hc) (abs_nonneg _)) (abs_nonneg _)
  have e1 : g (dil S u x) - g x =
      (Ψ (dil S u x) (π x (dil S u x)) - Ψ (dil S u x) (π x x)) +
        (Ψ (dil S u x) (π x x) - Ψ x (π x x)) := by
    rw [hgy x hx u hu hux, hgx x hx]
    ring
  have e2 : ∑ b ∈ I, (∑ c ∈ S, N b c * |x c|) * |u - 1| =
      (∑ c ∈ S, (∑ b ∈ I, N b c) * |x c|) * |u - 1| := by
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  calc |g (dil S u x) - g x|
      ≤ |Ψ (dil S u x) (π x (dil S u x)) - Ψ (dil S u x) (π x x)| +
          |Ψ (dil S u x) (π x x) - Ψ x (π x x)| := by
        rw [e1]
        exact abs_add_le _ _
    _ ≤ (∑ b ∈ I, (∑ c ∈ S, N b c * |x c|) * |u - 1|) +
          (∑ c ∈ S, βF c * |x c|) * |u - 1| :=
        add_le_add ((hsens x hx u hu hux).trans (Finset.sum_le_sum hterm)) (hfro x hx u hu hux)
    _ = (∑ c ∈ S, (βF c + ∑ b ∈ I, N b c) * |x c|) * |u - 1| := by
        rw [e2, ← add_mul, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ (∑ c ∈ S, β c * |x c|) * |u - 1| :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun c hc =>
            mul_le_mul_of_nonneg_right (hclos c hc) (abs_nonneg _)) (abs_nonneg _)

end Root

/-! ## 2. Blind, high positive, or table: an invariant of passes and steps -/

section Tri
variable {L : ℕ}

/-- **A positive atom of grade at least `m`.** -/
abbrev HighPos (X : State L) (m : ℕ) (j : X.aIdx) : Prop :=
  ∃ p x α I0, (X.atom j).kind = .pos p x α I0 ∧ m ≤ p

/-- **Every atom is blind to the two labels, or a positive atom of grade `≥ m`, or a table.** -/
def Tri (X : State L) (m : ℕ) (u v : Config L) : Prop :=
  ∀ j, dd (X.atom j).op u v = 0 ∨ HighPos X m j ∨ (X.atom j).IsTable

/-- **A completed pass keeps `Tri … m` when `m ≤ a_K`**: old atoms verbatim, new atoms are promoted
selected ordinary records, of grade `≥ a_K`. -/
theorem tri_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) {m : ℕ} {u v : Config L} (h : Tri Y.st m u v)
    (hm : m ≤ P.a Y.st.k) : Tri (FC.cpassC P Y π lng).st m u v := by
  rintro (j | i)
  · exact h j
  · refine Or.inr (Or.inl ⟨_, _, _, _, rfl, ?_⟩)
    have hi : i.1 ∈ (Weak.sel P Y.st).filter fun i => ¬ lng i := i.2
    exact hm.trans (QCDesc.res_grade_bounds P Y ⟨i.1, (Finset.mem_filter.1 hi).1⟩).1

/-- A new table of a step of the copy is a table (either mode). -/
theorem outAtom_isTable {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    (outAtom g cn (.inr τ)).IsTable := by
  refine ⟨g.tCore τ, g.rho τ, ?_⟩
  show (cond (cn τ)
      (⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩ :
        Atom L g.part.n)
      (g.toStrongData.out.atom (.inr τ))).kind = _
  cases cn τ <;> rfl

/-- **A strong step of the copy keeps `Tri`**: unassigned atoms verbatim, new atoms are tables. -/
theorem tri_outStR (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) {m : ℕ}
    {u v : Config L} (h : Tri Z.st m u v) :
    Tri (outStR (stepDataT P Z R' bs t) cn) m u v := by
  rintro (j | τ)
  · exact h j.1
  · refine Or.inr (Or.inr ?_)
    show (outAtom (stepDataT P Z R' bs t) cn (Sum.inr τ)).IsTable
    exact outAtom_isTable (stepDataT P Z R' bs t) cn τ

/-- **Right after the step of the birth `τ₀`, `Tri` holds for every `m`**: an unassigned bare or positive
atom is blind to labels that agree off `clip L B` (`unassigned_blind`), every other atom is a table. -/
theorem tri_base (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) (τ₀ : TIx L bs)
    (hsupp : QUT1Ref.AtomSupp Z.st) {u v : Config L} (huv : ∀ i, i ∉ clip L (tB τ₀) → u i = v i)
    (m : ℕ) : Tri (outStR (stepDataT P Z R' bs t) cn) m u v := by
  rintro (j | τ)
  · by_cases ht : (Z.st.atom j.1).IsTable
    · exact Or.inr (Or.inr ht)
    · exact Or.inl (unassigned_blind Z hsupp (tB τ₀) j.1 ht
        ((asgA_none_iff P Z R' bs t j.1).1 j.2 τ₀) huv)
  · refine Or.inr (Or.inr ?_)
    show (outAtom (stepDataT P Z R' bs t) cn (Sum.inr τ)).IsTable
    exact outAtom_isTable (stepDataT P Z R' bs t) cn τ

/-- **The read of the positive atoms of grade `≥ m`.** -/
def highPos (X : State L) (m : ℕ) (u v : Config L) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => HighPos X m j), dd (X.atom j).op u v

/-- **Under `Tri` and the named claim `QCDesc.OtherTablesBlind`, the read of the atoms other than the
core's table is the read of the positive atoms of grade `≥ m`.** -/
theorem rest_eq_highPos {X : State L} {m : ℕ} {u v : Config L} {j₀ : X.aIdx} (ht : Tri X m u v)
    (hj₀ : (X.atom j₀).IsTable) (hob : QCDesc.OtherTablesBlind X u v j₀) :
    ∑ j ∈ Finset.univ.erase j₀, dd (X.atom j).op u v = highPos X m u v := by
  have hL : ∑ j ∈ Finset.univ.erase j₀, dd (X.atom j).op u v =
      ∑ j, if j ≠ j₀ then dd (X.atom j).op u v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_ne']
  rw [hL]
  unfold highPos
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hh : HighPos X m j
  · have hne : j ≠ j₀ := by
      intro hjj
      rw [hjj] at hh
      obtain ⟨p, x, α, I0, hk, -⟩ := hh
      obtain ⟨K, ρ, hK⟩ := hj₀
      rw [hK] at hk
      cases hk
    rw [ite_eq_left hne, ite_eq_left hh]
  · rw [ite_eq_right hh]
    by_cases hj : j = j₀
    · rw [ite_eq_right (not_not.2 hj)]
    · rw [ite_eq_left hj]
      rcases ht j with h0 | h1 | h2
      · exact h0
      · exact absurd h1 hh
      · have h3 := hob j hj h2
        unfold dd
        rw [h3, sub_self]

open scoped Matrix.Norms.L2Operator in
/-- The size of the read: at most twice the masses of the positive atoms of grade `≥ m`. -/
theorem abs_highPos_le (X : State L) (m : ℕ) (u v : Config L) :
    |highPos X m u v| ≤ ∑ j ∈ Finset.univ.filter (fun j => HighPos X m j), 2 * ‖(X.atom j).op‖ :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_dd_le _ u v)

open scoped Matrix.Norms.L2Operator in
/-- **The size of the read under (J6)**: `|highPos X m| ≤ Σ 2 α_j Γ^{p_j}` over the positive atoms of grade
`p_j ≥ m` (`PX.J6.pos`: `‖op‖ ≤ α Γ^p`). A size, not a two-point modulus. -/
theorem abs_highPos_le_J6 {P : PX.Params} {X : State L} (h6 : PX.J6 P X) (m : ℕ) (u v : Config L) :
    |highPos X m u v| ≤ ∑ j ∈ Finset.univ.filter (fun j => HighPos X m j),
      2 * P.M (X.atom j).weight (X.atom j).grade := by
  refine (abs_highPos_le X m u v).trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨p, x, α, I0, hk, -⟩ := (Finset.mem_filter.1 hj).2
  have h := h6.pos j p x α I0 hk
  have hw : (X.atom j).weight = α := by simp only [Atom.weight, hk]
  have hg : (X.atom j).grade = p := by simp only [Atom.grade, hk]
  rw [hw, hg]
  linarith

end Tri

/-! ## 3. Along the copy of a row -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The PX clock of the copy advances by one per history clock. -/
theorem clock_runR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (j : ℕ) :
    (runR F par' γ L e r R cn x (j + 1)).Y.st.k = (runR F par' γ L e r R cn x j).Y.st.k + 1 := by
  rw [runR_succ_st]
  rfl

/-- **`Tri` along the copy** from a clock `k₁` on, at the level `m ≤ a_{K₁}` (`K₁` the PX clock at `k₁`),
for a monotone schedule. -/
theorem tri_runR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {m : ℕ} {u v : Config L}
    {k₁ : ℕ} (hbase : Tri (runR F par' γ L e r R cn x k₁).Y.st m u v)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a)
    (hm : m ≤ (WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x k₁).Y.st.k) :
    ∀ N, k₁ ≤ N → Tri (runR F par' γ L e r R cn x N).Y.st m u v ∧
      (runR F par' γ L e r R cn x k₁).Y.st.k ≤ (runR F par' γ L e r R cn x N).Y.st.k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact ⟨hbase, le_rfl⟩
  | succ N _ ih =>
    obtain ⟨ht, hk⟩ := ih
    have hpass : Tri (FC.wPassC par' (WT F par' γ (ofBox e x))
        (runR F par' γ L e r R cn x N)).st m u v :=
      tri_cpassC _ _ _ _ ht (hm.trans (hmono hk))
    refine ⟨?_, ?_⟩
    · rw [runR_succ_st]
      exact tri_outStR _ _ _ _ _ _ hpass
    · rw [clock_runR]
      exact hk.trans (Nat.le_succ _)

/-- **At the row's clock, every atom of the copy's state is blind, a table, or a positive atom of grade
`≥ a_{K₁}`**, `K₁` the PX clock right after the step of the birth `τ₀` of clock `k < jOf`: from `AtomSupp` of
the post-pass state of clock `k`, the labels equal off `clip L B`, and a monotone schedule. -/
theorem tri_row (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r R cn x k).st)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a) :
    Tri (runR F par' γ L e r R cn x (jOf F.par e)).Y.st
      ((WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x (k + 1)).Y.st.k)
      (labL r.2.2.1) (labL r.2.2.2) := by
  have hbase : Tri (runR F par' γ L e r R cn x (k + 1)).Y.st
      ((WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x (k + 1)).Y.st.k)
      (labL r.2.2.1) (labL r.2.2.2) := by
    rw [runR_succ_st]
    exact tri_base _ _ _ _ _ _ τ₀ hsupp huv _
  exact (tri_runR F par' γ L e r R cn x hbase hmono le_rfl (jOf F.par e) hk).1

/-- **The remainder of an earlier core is the read of the positive atoms of grade `≥ a_{K₁}`.** For a birth
`τ₀` of a clock `k < jOf` written canonically whose block no later birth meets: under (BS) at its step, the
support of its birth matrix on `S'` (`clip L B ⊆ S' ⊆ clip L S`), `AtomSupp` of the post-pass state of clock
`k`, the row's labels equal off `clip L B`, a monotone schedule, and the named claim that every table of the
row's state other than the core's is blind (`QCDesc.OtherTablesBlind`). -/
theorem feR_sub_lam_highPos (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r R cn x k).st)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a)
    (hob : ∀ j₀, QCDesc.OtherTablesBlind (runR F par' γ L e r R cn x (jOf F.par e)).Y.st
      (labL r.2.2.1) (labL r.2.2.2) j₀) :
    FeR F par' γ L e r R cn x - lamD F par' γ L e r R cn x k τ₀ =
      highPos (runR F par' γ L e r R cn x (jOf F.par e)).Y.st
        ((WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x (k + 1)).Y.st.k)
        (labL r.2.2.1) (labL r.2.2.2) := by
  obtain ⟨j₀, hop, ρ, hkind⟩ := QCPers.hasTab_runR F par' γ L e r R cn x k (jOf F.par e) hk τ₀ h₀ hlast
  have hA : (gC F par' γ L e r R cn x k).Atab τ₀ =
      birthOp (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀) :=
    QCPers.atabT_eq _ _ _ _ (F.D L) _ hs τ₀
  have hop' : ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).op =
      canonTab (clip L (tB τ₀)) (birthOp (F.Pr γ (ofBox e x))
        (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)) := by
    rw [← hA]
    exact hop
  have ht := tri_row F par' γ L e r R cn x hk τ₀ hsupp huv hmono
  rw [feR_eq_tab_add F par' γ L e r R cn x j₀ hop',
    lamD_eq_tabΛ F par' γ L e r R cn x τ₀ hK hQ hS (fun i _ hi => huv i hi),
    ← rest_eq_highPos ht ⟨_, ρ, hkind⟩ (hob j₀)]
  ring

end Row

/-! ## 4. The radial statement for earlier cores, and the radial core row -/

section Rad
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}

/-- **THE NAMED STATEMENT for earlier cores** (it replaces the sizes on paper): on the domain `D`, for the
provider family `Rx` and the modes `cn`, the read of the positive atoms of grade `≥ m₁ x` of the row's state
has the two-point radial modulus `β` along `S`: asked only at pairs `x`, `dil S u x` of `D`. -/
def HighPosRad (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (D : Set (coords e → ℝ)) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |highPos (runR F par' γ L e r (Rx (dil S u x)) cn (dil S u x) (jOf F.par e)).Y.st
          (m₁ (dil S u x)) (labL r.2.2.1) (labL r.2.2.2) -
        highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1)
          (labL r.2.2.2)| ≤
      (∑ c ∈ S, β c * |x c|) * |u - 1|

/-- **The radial core row of an earlier core on a domain `D`.** From an M4 block on `D` whose eigenvalue
difference is `lamD` of the provider run (`hlam`), the row function equal to the copy's row value on `D`
(`hF`), the identity `FeR − lamD = highPos` on `D` (`hid`: `feR_sub_lam_highPos`), and the named radial
statement `HighPosRad` with rates `β ≥ 0`, `Σ_{c∈S} β_c ≤ ε^{κ_B m}/5`. -/
def coreRowRad_of_highPos {r : RowKey} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 F γ e n D) (Fx : (coords e → ℝ) → ℝ) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ)
    (β : coords e → ℝ)
    (hF : ∀ x ∈ D, Fx x = FeR F par' γ L e r (Rx x) cn x)
    (hlam : ∀ x ∈ D, eigΛ M.K M.ia M.ib x = lamD F par' γ L e r (Rx x) cn x k τ₀)
    (hid : ∀ x ∈ D, FeR F par' γ L e r (Rx x) cn x - lamD F par' γ L e r (Rx x) cn x k τ₀ =
      highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1)
        (labL r.2.2.2))
    (hrad : HighPosRad F par' γ L e r D M.S Rx cn m₁ β)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β c)
    (budget : ∑ c ∈ M.S, β c ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * M.m)) :
    QCPair.CoreRowRad F γ e n D Fx where
  S := M.S
  S_ne := M.S_ne
  m := M.m
  m_le := M.m_le
  d := M.d
  K := M.K
  K_herm := M.K_herm
  K_hom := M.K_hom
  ia := M.ia
  ib := M.ib
  N := M.N
  N_nonneg := M.N_nonneg
  norm := M.norm
  test := M.test
  β := β
  β_nonneg := β_nonneg
  budget := budget
  rad := by
    intro x hx u hu hux
    have e1 : Fx x - eigΛ M.K M.ia M.ib x =
        highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1)
          (labL r.2.2.2) := by
      rw [hF x hx, hlam x hx, hid x hx]
    have e2 : Fx (dil M.S u x) - eigΛ M.K M.ia M.ib (dil M.S u x) =
        highPos (runR F par' γ L e r (Rx (dil M.S u x)) cn (dil M.S u x) (jOf F.par e)).Y.st
          (m₁ (dil M.S u x)) (labL r.2.2.1) (labL r.2.2.2) := by
      rw [hF _ hux, hlam _ hux, hid _ hux]
    rw [e1, e2]
    exact hrad x hx u hu hux

end Rad

end QUCore
