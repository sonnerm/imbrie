import imbrie.QCTab
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUO2aRun
import imbrie.QCRem
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun

/-! # QCPers · persistence of the core's table (question (v): the hypothesis `hpers` of `QCTab`)

`QCTab.feR_eq_lam_add` assumes `hpers`: an atom `j₀` of the row's state has the operator
`canonTab (clip L B) (birthOp P (zR … k) C B)` of the core `(k, (C, B, S))`. Its three parts:

* (a) the core's step writes the table canonically: definitional for the table mode `cn = true`
  (`QCTab.outAtom_canon`; `hasTab_new` adds the kind `.table (clip L B) ρ`).
* (b) `Atab τ = birthOp P Z C B`: NOT a consequence of "last birth"; it is the unique assignment of (BS)
  `I1VFrame.BirthSep` (upstream `I1VFrame.Atab_eq`; `atabT_eq` restates it for `stepDataT`).
* (c) the table is still an atom of the row's state with the same operator: **definitional, given that no
  birth of a clock strictly between the core's and the row's has a block `clip L B'` meeting `clip L B`**
  (the core is the LAST birth meeting its own block). Proof on the definitions:
  - a pass keeps every atom verbatim (`FC.wstate`: `atom (.inl j) = X.atom j`): `hasTab_cpassC`;
  - a table atom of quantum interval `K` is assigned to a birth `B'` iff `K ∩ clip L B'` is nonempty
    (`RS.AsgAtom`): `asgAtom_table`;
  - an unassigned atom is only rebooked by a strong step (`PX.StrongData.out`: `atom (.inl j) =
    (atom j).rebook`, operator and kind unchanged), for any rotations and table modes: `hasTab_outR`.
  `hasTab_wRunR`: along the provider run copy; `hasTab_runR`: at a row.
* **`hpers_of_last`**: (a) + (c): at a row, if the core's datum `cd.q` is a birth of the local history at
  clock `cd.k` written canonically and no birth of a clock in `(cd.k, jOf)` meets its block, then the row's
  state has an atom with operator `canonTab (clip L B) (Atab τ)`.
  **`hpers_of_last_sep`**: with (b) from (BS) at the core's step: the operator is
  `canonTab (clip L B) (birthOp P (zR … cd.k) C B)`: exactly `hpers` of `QCTab.feR_eq_lam_add`.

How `hlast` follows from "the core is the last birth containing the changed sites": a later birth whose block
meets the core's block contains the core's guard (nesting of an admissible history,
`I1UBirth.guard_sub_of_meets`), hence the changed sites: it would be a later birth containing them.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QCPers
open QPT1Price QPRLT1 QUO2aRun QCRem QCTab I1OpStep I1OpRun I1WRun

variable {L : ℕ}

/-- **The state has a table atom of quantum interval `K` with operator `A`.** -/
def HasTab (X : State L) (K : Finset (Fin L)) (A : Op L) : Prop :=
  ∃ j : X.aIdx, (X.atom j).op = A ∧ ∃ ρ, (X.atom j).kind = .table K ρ

/-- A table atom is assigned to a birth `B` iff its quantum interval meets `clip L B`. -/
theorem asgAtom_table {Z : GState L} {B : PP.Iv} {j : Z.st.aIdx} {K : Finset (Fin L)} {ρ : ℝ}
    (hk : (Z.st.atom j).kind = .table K ρ) : AsgAtom Z B j ↔ (K ∩ clip L B).Nonempty := by
  unfold AsgAtom
  rw [hk]

/-- **A pass keeps every table atom verbatim.** -/
theorem hasTab_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) {K : Finset (Fin L)} {A : Op L} (h : HasTab Y.st K A) :
    HasTab (PX.FC.cpassC P Y π lng).st K A := by
  obtain ⟨j, hop, ρ, hk⟩ := h
  exact ⟨.inl j, hop, ρ, hk⟩

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- **A strong step keeps a table atom whose quantum interval no birth of the step meets**: it is
unassigned, and an unassigned atom is only rebooked (any rotations, any table modes). -/
theorem hasTab_outR (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) {K : Finset (Fin L)} {A : Op L}
    (h : HasTab Z.st K A) (hdis : ∀ τ : TIx L bs, Disjoint K (clip L (tB τ))) :
    HasTab (outR (stepDataT P Z R' bs t) cn).st K A := by
  obtain ⟨j, hop, ρ, hk⟩ := h
  have hex : ¬ ∃ τ : TIx L bs, AsgAtom Z (tB τ) j := by
    rintro ⟨τ, hτ⟩
    rw [asgAtom_table hk] at hτ
    exact (Finset.not_disjoint_iff_nonempty_inter.2 hτ) (hdis τ)
  have hna : (stepDataT P Z R' bs t).asgA j = none := by
    show (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none
    simp only [hex, ↓reduceDIte]
  exact ⟨.inl ⟨j, hna⟩, hop, ρ, hk⟩

/-- **A new table written canonically** is a table atom of the output with quantum interval `clip L B_τ` and
operator `canonTab (clip L B_τ) (Atab τ)`. -/
theorem hasTab_new (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) (τ : (stepDataT P Z R' bs t).tIdx)
    (hcn : cn τ = true) :
    HasTab (outR (stepDataT P Z R' bs t) cn).st (clip L (tB τ))
      (canonTab (clip L (tB τ)) ((stepDataT P Z R' bs t).Atab τ)) := by
  refine ⟨.inr τ, outAtom_canon P Z R' bs t cn τ hcn, (stepDataT P Z R' bs t).rho τ, ?_⟩
  show (cond (cn τ)
      (⟨canonTab ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).Atab τ),
        .table ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).rho τ),
        {(stepDataT P Z R' bs t).tCell τ}⟩ : Atom L (stepDataT P Z R' bs t).part.n)
      ((stepDataT P Z R' bs t).toStrongData.out.atom (.inr τ))).kind = _
  rw [hcn]
  rfl

/-- (b): under (BS), the assigned sum of a birth is its birth matrix, for the step with any rotations
(`I1VFrame.Atab_eq`; `Atab` does not read the rotations). -/
theorem atabT_eq (D : Diag L) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (hs : I1VFrame.BirthSep P Z R' bs) (τ : TIx L bs) :
    (stepDataT P Z R' bs t).Atab τ = birthOp P Z (tC τ) (tB τ) :=
  I1VFrame.Atab_eq P D Z R' bs hs τ

end Step

section Run
variable (par : I1FRun.Params) (W : WPar)

/-- **Persistence along the provider run copy**: a table atom present after clock `k` is present at every
later clock `N`, with the same operator, if no birth of a clock in `(k, N)` has a block meeting its quantum
interval. -/
theorem hasTab_wRunR (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) {K : Finset (Fin L)} {A : Op L} (k : ℕ)
    (hk : HasTab (wRunR par W R cn ω o Y0 F0 H (k + 1)).Y.st K A) :
    ∀ N, k + 1 ≤ N →
      (∀ k', k < k' → k' < N → ∀ b ∈ birthsAt H k', Disjoint K (clip L b.2.1)) →
      HasTab (wRunR par W R cn ω o Y0 F0 H N).Y.st K A := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _; exact hk
  | succ N hN ih =>
    intro hlast
    have ih' := ih fun k' h1 h2 b hb => hlast k' h1 (Nat.lt_succ_of_lt h2) b hb
    rw [wRunR_succ]
    exact hasTab_outR W.P _ _ _ _ _
      (hasTab_cpassC W.P _ _ _ ih')
      (fun τ => hlast N (Nat.lt_of_succ_le hN) (Nat.lt_succ_self N) _ (List.get_mem _ τ.1))

end Run

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The step datum of clock `k` of the provider run of a row (the one `wStepR` uses). -/
abbrev stepK (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) :
    GData (zR F par' γ L e r R cn x k) :=
  stepDataT (WT F par' γ (ofBox e x)).P (zR F par' γ L e r R cn x k)
    (cc (commitBs (cfg (WT F par' γ (ofBox e x)).par (runR F par' γ L e r R cn x k).Y.st.k)
      (runR F par' γ L e r R cn x k).F (birthsAt (decH r.1) k)))
    (birthsAt (decH r.1) k)
    (fun i => R k ((birthsAt (decH r.1) k).get i) (zR F par' γ L e r R cn x k))

/-- **(a) + (c) at a row.** If the birth `τ` of the local history at clock `k` is written canonically and
no birth of a clock in `(k, N)` has a block meeting `clip L B_τ`, the state of the provider run at clock `N`
has an atom with operator `canonTab (clip L B_τ) (Atab τ)`. -/
theorem hasTab_runR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k N : ℕ) (hkN : k < N)
    (τ : TIx L (birthsAt (decH r.1) k)) (hcn : cn k ((birthsAt (decH r.1) k).get τ.1) = true)
    (hlast : ∀ k', k < k' → k' < N → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ)) (clip L b.2.1)) :
    HasTab (runR F par' γ L e r R cn x N).Y.st (clip L (tB τ))
      (canonTab (clip L (tB τ)) ((stepK F par' γ L e r R cn x k).Atab τ)) :=
  hasTab_wRunR par' _ R cn _ 0 _ _ _ k
    (hasTab_new _ _ _ _ _ (fun τ' => cn k ((birthsAt (decH r.1) k).get τ'.1)) τ hcn) N hkN hlast

/-- **`hpers` up to (b)**: the core's datum `cd.q` is the birth `τ` of the local history at clock `cd.k`,
written canonically; no birth of a clock in `(cd.k, jOf)` has a block meeting `clip L B`. Then the row's
state has an atom with operator `canonTab (clip L B) (Atab τ)`. -/
theorem hpers_of_last (cd : CoreDat L) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    (τ : TIx L (birthsAt (decH r.1) cd.k)) (hτ : (birthsAt (decH r.1) cd.k).get τ.1 = cd.q)
    (hcn : cn cd.k cd.q = true) (hkN : cd.k < jOf F.par e)
    (hlast : ∀ k', cd.k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (RS.clip L cd.q.2.1) (clip L b.2.1)) :
    ∃ j₀ : (runR F par' γ L e r R cn x (jOf F.par e)).Y.st.aIdx,
      ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).op =
        canonTab (RS.clip L cd.q.2.1) ((stepK F par' γ L e r R cn x cd.k).Atab τ) := by
  have hB : tB τ = cd.q.2.1 := by
    show ((birthsAt (decH r.1) cd.k).get τ.1).2.1 = cd.q.2.1
    rw [hτ]
  have h := hasTab_runR F par' γ L e r R cn x cd.k (jOf F.par e) hkN τ (by rw [hτ]; exact hcn)
    (by rw [hB]; exact hlast)
  rw [hB] at h
  obtain ⟨j₀, hop, -⟩ := h
  exact ⟨j₀, hop⟩

/-- **`hpers` of `QCTab.feR_eq_lam_add`** from: the datum is a birth of the local history written
canonically, (BS) at the core's step (unique assignment, part (b)), and no later birth before the row's
clock meets the core's block (part (c)). -/
theorem hpers_of_last_sep (cd : CoreDat L) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    (τ : TIx L (birthsAt (decH r.1) cd.k)) (hτ : (birthsAt (decH r.1) cd.k).get τ.1 = cd.q)
    (hcn : cn cd.k cd.q = true) (hkN : cd.k < jOf F.par e)
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x cd.k)
      (cc (commitBs (cfg (WT F par' γ (ofBox e x)).par (runR F par' γ L e r R cn x cd.k).Y.st.k)
        (runR F par' γ L e r R cn x cd.k).F (birthsAt (decH r.1) cd.k)))
      (birthsAt (decH r.1) cd.k))
    (hlast : ∀ k', cd.k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (RS.clip L cd.q.2.1) (clip L b.2.1)) :
    ∃ j₀ : (runR F par' γ L e r R cn x (jOf F.par e)).Y.st.aIdx,
      ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).op =
        canonTab (RS.clip L cd.q.2.1)
          (birthOp (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x cd.k) cd.q.1 cd.q.2.1) := by
  obtain ⟨j₀, hop⟩ := hpers_of_last F par' γ L e r cd R cn x τ hτ hcn hkN hlast
  refine ⟨j₀, ?_⟩
  rw [hop]
  have hA : (stepK F par' γ L e r R cn x cd.k).Atab τ =
      birthOp (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x cd.k) (tC τ) (tB τ) :=
    atabT_eq _ _ _ _ (F.D L) _ hs τ
  have hC : tC τ = cd.q.1 := by
    show ((birthsAt (decH r.1) cd.k).get τ.1).1 = cd.q.1
    rw [hτ]
  have hB : tB τ = cd.q.2.1 := by
    show ((birthsAt (decH r.1) cd.k).get τ.1).2.1 = cd.q.2.1
    rw [hτ]
  rw [hA, hC, hB]

end Row

end QCPers
