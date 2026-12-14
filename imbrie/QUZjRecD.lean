import imbrie.QUSwWit
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZjRecD · the selected-record diameter `Dr k` (Lemma N figure; block `QUZj` of D2)

Log `imbrie/QU_ZJ_log.md` §1. The plan's figure (`QU_PLAN_COLLAR.md` §4 C3: "selected records have
`|phys book| ≤ C_ph·grade < 183·a_{k+2} ≤ 348·a_{k+1}`") was used by `QUZi.famZ_F3` and derived nowhere.

**Truth check.** A selected record of the state of local clock `t` (PX clock `t + 1`) has grade
`a_{t+1} ≤ p < a_{t+2}` (`Weak.selSet`), a booking that is a booking (`GF.RosterSt.ordBk`) of at most `3 p`
cells ((J3), `ordJ3`). The register is well formed (`I1Geom.wfReg`, restricted to `Q` on the local run:
`QUSw.wfReg_restrict`) and the partition coherent with it (`GF.RunM.pcoh`). Upstream's Lemma N (`PP.A7_lemmaN`)
then bounds the SNAPPED hull of the physical booking (a union of stored cells containing it) by
`C_ph p` with `C_ph = (4/3)(3 + G/q₋) = (4/3)(3 + 2160/17) = 8844/51 ≈ 173.4` at `F3` (`G = 216`,
`q₋ = 17/10`; `β' = 1` suffices because `p ≥ a_{t+1}` for a selected record). With `a_{t+2} = ⌊9 a_{t+1}/5⌋`:
`diam ≤ C_ph (a_{t+2} − 1) − 1 < (8844/51)(9/5) a_{t+1} ≈ 312.1 a_{t+1}`. So **`Dr t ≤ 313 a_{t+1}`**; the plan's
`348 a_{t+1}` is TRUE with room (its `183` is not reproduced; `173.4 · 1.9 = 329.5` with the cruder ratio).

* `book_diam`: generic: a booking of `≤ 3 n` cells, `n ≥ a_{k+1}`, at a state coherent with a `WFReg`
  register spans at most `C_ph n − 1` sites (the diameter, not only the card of `RP.booking_length_beta`);
* `recD_wRunC` (the completed run at an admissible history) and **`recD_loc`** (the LOCAL run: any input,
  any rule, clocks `t ≤ j + 1`): every selected record spans at most `C_ph · grade − 1` sites;
* **`recD_loc_F3`**: at `F3`, `b ≤ a + 313 aT(t+1)`; **`recD_loc_F3_348`**: the plan's figure, in the exact
  shape of `QUZi.ClockOpen.recD`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL ImbrieModel PX PX.PW PX.RS PX.FC I1WRun
open QPRun QPT1Price QPRLT1

variable {L : ℕ}

/-- **Lemma N in diameter form**: a booking `Bk` of at most `3 n` cells (`n ≥ a_{k+1}`) of a state whose
partition is coherent with a well-formed register spans at most `C_ph n − 1` sites. -/
theorem book_diam {par : PP.RegParams} {k : ℕ} {R : PP.Reg} {X : State L} (hWF : PP.WFReg par k R)
    (hPC : PCoh X R) (Cph : ℝ) (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / par.qm) ≤ Cph)
    (Bk : Finset (Fin X.part.n)) (hB : X.part.IsBooking Bk) (n : ℕ) (hn : par.a (k + 1) ≤ n)
    (hc : Bk.card ≤ PP.sCells * n) :
    ∀ a ∈ X.part.phys Bk, ∀ b ∈ X.part.phys Bk, (b.val : ℝ) + 1 ≤ a.val + Cph * n := by
  intro a ha b hb
  have hd := regInv_cells_disjoint (par := par) (k := k + 1) (R := R) hWF
  set S := X.part.phys Bk with hSdef
  have hU := PP.unionOfCells_snap R.cells hd (ivOf S)
  have hq : PP.qcount R.cells (PP.snap R.cells (ivOf S)) ≤ PP.sCells * n :=
    (rsI_qcount_le hPC hd hB).trans hc
  have hlen := (PP.A7_lemmaN par k R hWF 1 Cph one_pos le_rfl (by simpa using hCph) _ hU.1).1 n hn hq
  have hsub : S ⊆ clip L (PP.snap R.cells (ivOf S)) := (rsI_sub_clip_ivOf S).trans (clip_mono hU.2)
  obtain ⟨ha1, -⟩ := mem_clip.1 (hsub ha)
  obtain ⟨-, hb2⟩ := mem_clip.1 (hsub hb)
  have hl : (b.val : ℤ) + 1 ≤ a.val + ((PP.snap R.cells (ivOf S)).len : ℤ) := by
    unfold PP.Iv.len
    omega
  have hl' : ((b.val : ℕ) : ℝ) + 1 ≤ ((a.val : ℕ) : ℝ) + ((PP.snap R.cells (ivOf S)).len : ℝ) := by
    exact_mod_cast hl
  linarith

/-- **The selected-record diameter at a state with `RosterSt`, a `WFReg` register and a coherent
partition**: a selected record spans at most `C_ph · grade − 1` sites. -/
theorem sel_diam {P : Params} {par : PP.RegParams} {k : ℕ} {R : PP.Reg} {X : State L}
    (hWF : PP.WFReg par k R) (hPC : PCoh X R) (hR : GF.RosterSt P X) (ha : P.a X.k = par.a (k + 1))
    (hs : P.s = PP.sCells) (Cph : ℝ) (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / par.qm) ≤ Cph)
    {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    ∀ a ∈ X.part.phys (X.ord.entry i).book, ∀ b ∈ X.part.phys (X.ord.entry i).book,
      (b.val : ℝ) + 1 ≤ a.val + Cph * (X.ord.entry i).grade :=
  book_diam hWF hPC Cph hCph _ (hR.ordBk i) _ (ha ▸ QUSw.grade_of_sel hi) (hs ▸ hR.ordJ3 i)

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
  {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The selected-record diameter on the LOCAL completed run** (any input `x`, any rule `D`, clock
`t ≤ j + 1`): `diam ≤ C_ph · grade − 1`, `C_ph ≥ (4/3)(3 + G/q₋)`; and the grade is `< a_{t+2}`. -/
theorem recD_loc (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1)
    (Cph : ℝ) (hCph : 4 / 3 * ((PP.sCells : ℝ) + F.par.G / F.par.qm) ≤ Cph)
    {i : (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ (ofBox e x)) (QUGCbStmt.runLD F par' γ L e r D x t).Y.st) :
    ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.entry i).grade < F.par.a (t + 2) ∧
    ∀ a ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.entry i).book,
      ∀ b ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.entry i).book,
      (b.val : ℝ) + 1 ≤ a.val + Cph * ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.entry i).grade := by
  have hM := QUSur.runM_loc hL hW D x t ht
  have hWF : PP.WFReg F.par t (QUGCbStmt.runLD F par' γ L e r D x t).F := by
    have hF : (QUGCbStmt.runLD F par' γ L e r D x t).F = I1Geom.fReg F.par (decH r.1) t := hM.F
    rw [hF, QUGCdReg.fReg_decH hW ht]
    exact QUSw.wfReg_restrict (QUGSep.admG_wit hW) (Qiv e) t
  have hk : (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.k = t + 1 := hM.k
  have ha : (F.Pr γ (ofBox e x)).a (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.k = F.par.a (t + 1) := by
    rw [hk]; exact hL.sched.a (t + 1)
  refine ⟨?_, sel_diam hWF hM.pcoh hM.roster.st ha hL.sched.s Cph hCph hi⟩
  have hb := (WeakA.mem_selSet_of_mem_sel _ hi).2
  have e1 : (F.Pr γ (ofBox e x)).b (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.k = F.par.a (t + 2) := by
    show (F.Pr γ (ofBox e x)).a ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.k + 1) = _
    rw [hk]; exact hL.sched.a (t + 2)
  rw [e1] at hb
  exact hb

end Loc

section F3
open QPConstEx QXFinal3

/-- `(4/3)(3 + G/q₋) = 8844/51` at `F3`. -/
theorem cph_F3 (P : DisorderLaw) (q : Par) :
    4 / 3 * ((PP.sCells : ℝ) + (F3 P q).par.G / (F3 P q).par.qm) = 8844 / 51 := by
  have hG : (F3 P q).par.G = 216 := rfl
  have hq : (F3 P q).par.qm = 17 / 10 := rfl
  rw [hG, hq]
  simp only [PP.sCells]
  norm_num

/-- **The selected-record diameter at `F3` on the local run**: `b ≤ a + 313 aT(t+1)` (any input, any rule,
`t ≤ j + 1`). -/
theorem recD_loc_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ}
    {K : Count.Consts} (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) C θ0 β' K)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ i ∈ Weak.sel ((F3 P q).Pr γ (ofBox e x)) (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st,
    ∀ a ∈ (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      ∀ b ∈ (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      b.val ≤ a.val + 313 * aT (t + 1) := by
  intro i hi a ha b hb
  obtain ⟨hg, hd⟩ := recD_loc hL hW D x ht (8844 / 51) (cph_F3 P q).le hi
  have h := hd a ha b hb
  have hg' : ((QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.entry i).grade + 1 ≤ aT (t + 2) := hg
  have h9 : 5 * aT (t + 2) ≤ 9 * aT (t + 1) := by
    rw [aT_succ_succ]
    omega
  have hgR : (((QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.entry i).grade : ℝ) + 1 ≤
      aT (t + 2) := by exact_mod_cast hg'
  have h9R : 5 * (aT (t + 2) : ℝ) ≤ 9 * aT (t + 1) := by exact_mod_cast h9
  have hgr0 : (0 : ℝ) ≤ ((QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.entry i).grade :=
    Nat.cast_nonneg _
  have hR : (b.val : ℝ) ≤ a.val + 313 * aT (t + 1) := by nlinarith
  exact_mod_cast hR

/-- **The plan's Lemma N figure `Dr t ≤ 348 a_{t+1}`**, in the shape of `QUZi.ClockOpen.recD` (with
`Dr t = 348 aT(t+1)`). -/
theorem recD_loc_F3_348 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ}
    {K : Count.Consts} (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) C θ0 β' K)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ i ∈ Weak.sel ((F3 P q).Pr γ (ofBox e x)) (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st,
    ∀ a ∈ (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      ∀ b ∈ (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      b.val ≤ a.val + 348 * aT (t + 1) := fun i hi a ha b hb =>
  (recD_loc_F3 P q hL hW D x ht i hi a ha b hb).trans (by have := aT_pos (t + 1); omega)

end F3

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.FC I1WRun
open QPRun QPT1Price QPRLT1
variable {L : ℕ}
open QPConstEx QXFinal3

theorem cph_F3g (P : DisorderLaw) (q : Par) :
    4 / 3 * ((PP.sCells : ℝ) + (F3g Crec P q).par.G / (F3g Crec P q).par.qm) = 8844 / 51 := by
  have hG : (F3g Crec P q).par.G = 216 := rfl
  have hq : (F3g Crec P q).par.qm = 17 / 10 := rfl
  rw [hG, hq]
  simp only [PP.sCells]
  norm_num

theorem recD_loc_F3g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ}
    {K : Count.Consts} (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) C θ0 β' K)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ i ∈ Weak.sel ((F3g Crec P q).Pr γ (ofBox e x)) (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st,
    ∀ a ∈ (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      ∀ b ∈ (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      b.val ≤ a.val + 313 * aT (t + 1) := by
  intro i hi a ha b hb
  obtain ⟨hg, hd⟩ := recD_loc hL hW D x ht (8844 / 51) (cph_F3g (Crec := Crec) P q).le hi
  have h := hd a ha b hb
  have hg' : ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.ord.entry i).grade + 1 ≤ aT (t + 2) := hg
  have h9 : 5 * aT (t + 2) ≤ 9 * aT (t + 1) := by
    rw [aT_succ_succ]
    omega
  have hgR : (((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.ord.entry i).grade : ℝ) + 1 ≤
      aT (t + 2) := by exact_mod_cast hg'
  have h9R : 5 * (aT (t + 2) : ℝ) ≤ 9 * aT (t + 1) := by exact_mod_cast h9
  have hgr0 : (0 : ℝ) ≤ ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.ord.entry i).grade :=
    Nat.cast_nonneg _
  have hR : (b.val : ℝ) ≤ a.val + 313 * aT (t + 1) := by nlinarith
  exact_mod_cast hR

theorem recD_loc_F3_348g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ}
    {K : Count.Consts} (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) C θ0 β' K)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ i ∈ Weak.sel ((F3g Crec P q).Pr γ (ofBox e x)) (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st,
    ∀ a ∈ (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      ∀ b ∈ (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r D x t).Y.st.ord.entry i).book,
      b.val ≤ a.val + 348 * aT (t + 1) := fun i hi a ha b hb =>
  (recD_loc_F3g P q hL hW D x ht i hi a ha b hb).trans (by have := aT_pos (t + 1); omega)

end QUZi
