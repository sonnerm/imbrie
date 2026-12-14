import imbrie.QUSurForm
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUSwCoverT · the operator clause `opIn` at every clock from a witness-side cover

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSw`. Log: `imbrie/QU_SW_log.md` §3.

S1 is excluded (`QUSwWit`): neither run refuses a selected record. What remains for `QUSur.OpInLoc` /
`QUSur.OpInForm` at a clock `t ≥ 1` is a COVER: every non-table atom of the local state after the pass
of clock `t` that is assigned to a birth `τ` of the local history acts inside the physical booking of some
non-table atom of the WITNESS's state after the pass of clock `t` assigned to `B_τ`. G5 then finishes,
exactly as at clock 0 (QUSup's `Cover0`): the witness's guard `S_τ` contains every such booking
((A2) of `AdmC`, `GF.a2_of_admC`). For a record common to both rosters the witness's atom is the same
record, now promoted on both sides (`QUSwWit.mem_short_rowWit`, `noRefusal_local`).

* `witTIx`: a birth of clock `t` of the local history is one of the witness, same `B`, `S`;
* `CoverT`, `CoverTF` (completed and formal local state), **`opInLoc_of_coverT`**,
  **`opInForm_of_coverTF`**.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QUSw

open MBL ImbrieModel PX PX.PW PX.RS PX.FC I1OpStep I1OpRun
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

section Cover
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **A birth of clock `t` of the local history is a birth of the witness**, with the same `B`, `S`
(QUSup's `witTIx0` at every clock). -/
theorem witTIx (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (τ : TIx L (birthsAt (decH r.1) t)) :
    ∃ τ' : TIx L (birthsAt H t), tB τ' = tB τ ∧ I1VCompose.tS τ' = I1VCompose.tS τ := by
  have hm : (birthsAt (decH r.1) t).get τ.1 ∈ birthsAt H t :=
    QUGCdReg.births_decH hW (List.get_mem _ _)
  obtain ⟨m, hmget⟩ := List.get_of_mem hm
  refine ⟨⟨m, ?_⟩, ?_, ?_⟩
  · show (clip L ((birthsAt H t).get m).2.1).Nonempty
    rw [hmget]
    exact τ.2
  · show ((birthsAt H t).get m).2.1 = ((birthsAt (decH r.1) t).get τ.1).2.1
    rw [hmget]
  · show ((birthsAt H t).get m).2.2 = ((birthsAt (decH r.1) t).get τ.1).2.2
    rw [hmget]

/-- **(A2) of the witness at the births of clock `t` of the local history**: the bookings of the
witness's assigned atoms lie in the guard. -/
theorem asgSitesW_sub (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ}
    (τ : TIx L (birthsAt (decH r.1) t)) :
    asgSites (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)) (tB τ) ⊆
      clip L (I1VCompose.tS τ) := by
  obtain ⟨τ', hB, hS⟩ := witTIx hW τ
  have h := GF.a2_of_admC hW.2.1 t τ'
  rw [hB, hS] at h
  exact h

/-- **The cover at clock `t`** (completed local state): every non-table atom of the local state after
the pass of clock `t` assigned to a birth `τ` of the local history acts inside the physical booking of a
non-table atom of the witness's state after the pass of clock `t` assigned to `B_τ`. -/
def CoverT (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (D : Diag L) (x : coords e → ℝ) (t : ℕ) : Prop :=
  ∀ (τ : TIx L (birthsAt (decH r.1) t)) (i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx),
    AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ) i →
    ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable →
    ∃ i' : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.aIdx,
      AsgAtom (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)) (tB τ) i' ∧
      ¬ ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.atom i').IsTable ∧
      MFI.SupportedOn
        ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.part.phys
          ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.atom i').book)
        ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).op

/-- **The cover at clock `t`, formal local state** (QUSur's `formD`). -/
def CoverTF (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (D : Diag L) (x : coords e → ℝ) (t : ℕ) : Prop :=
  ∀ (τ : TIx L (birthsAt (decH r.1) t)) (i : (QUSur.formD F par' γ L e r D x t).st.aIdx),
    AsgAtom (QUSur.formD F par' γ L e r D x t) (tB τ) i →
    ¬ ((QUSur.formD F par' γ L e r D x t).st.atom i).IsTable →
    ∃ i' : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.aIdx,
      AsgAtom (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)) (tB τ) i' ∧
      ¬ ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.atom i').IsTable ∧
      MFI.SupportedOn
        ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.part.phys
          ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)).st.atom i').book)
        ((QUSur.formD F par' γ L e r D x t).st.atom i).op

/-- The physical booking of an assigned non-table atom lies in `asgSites`. -/
theorem phys_sub_asgSites {Z : GState L} {B : PP.Iv} {i : Z.st.aIdx} (ha : AsgAtom Z B i)
    (hnt : ¬ (Z.st.atom i).IsTable) : Z.st.part.phys (Z.st.atom i).book ⊆ asgSites Z B := by
  intro z hz
  unfold asgSites
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hnt⟩, hz⟩

/-- **`opIn` of clock `t` on the local completed run from the cover** (any input, any rule, any clock). -/
theorem opInLoc_of_coverT (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    {t : ℕ} (hc : CoverT F par' γ L e r ω μ H D x t) : QUSur.OpInLoc F par' γ L e r D x t := by
  intro τ i ha hnt
  obtain ⟨i', ha', hnt', hsupp⟩ := hc τ i ha hnt
  exact hsupp.mono ((phys_sub_asgSites ha' hnt').trans (asgSitesW_sub hW τ))

/-- **`opIn` of clock `t` on the local formal run from the formal cover.** -/
theorem opInForm_of_coverTF (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    {t : ℕ} (hc : CoverTF F par' γ L e r ω μ H D x t) : QUSur.OpInForm F par' γ L e r D x t := by
  intro τ i ha hnt
  obtain ⟨i', ha', hnt', hsupp⟩ := hc τ i ha hnt
  exact hsupp.mono ((phys_sub_asgSites ha' hnt').trans (asgSitesW_sub hW τ))

end Cover

end QUSw
