import imbrie.QRYCPiv
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPGeoFzNum
import imbrie.QPPiv9aRep
import imbrie.QPPiv9bSpine
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel

/-! # QRYC · the class package (Y side) reduced to named leaves

Log: `QR_YC_log.md`; work order: `QRYC_workorder.md`. New file; no existing file edited.

**Design.**
* `ActWinR` and `TagNodupR` are fields of `QPPiv9b.ClsInputsE(g)` but NO consumer reads them
  (`ySlotsR_of_clsInputsE(g)` discards them with `-`). `ClsInputsCg` is `ClsInputsEg` without those two fields
  (`clsInputsCg_of_Eg`: a strict weakening). The sibling top theorem over it is `QRYCTop.qaStatement_topC_new`.
  If the thin-budget prover needs `ActWinR`, it is an internal lemma of that item, not a package field.
* The pivot fields (`BoxGdRU`, `PivSafeE`) are proved at every `ConstRec` (`QRYCPiv`), so what is left is
  `K_A ≥ cQneed`, the five budget clauses of `ClsBudgetsW` and `HallSlotsW`.
* `HallSlotsW` is split into four leaves. Three do not depend on the Hall data and are stated for EVERY
  witness that `OwnOK` admits (`BlkNeW`, `BlkDimW`) or for EVERY Hall data (`TagSumW`); only the distance
  clause keeps the existential `∃ H` (`HallDistW`). `hallSlotsW_of_leaves` reassembles them.
* `ClsLeavesg`: the frozen leaf conjunction at one choice of `K_A, p', zs, ps`; `clsInputsCg_of_leaves`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover
  QPBXTC QPBXTCStop QXFinal3

namespace QRYC

open CLEx QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QPGeoFz QPPiv9a QPPiv9b QPBXTCLink QPSpine

/-! ## 1. The Hall leaves (generic family) -/

section HallLeaves
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (G : DRGeoP) (k : YConsts)
  (pr : ClsPar) (zs ps : ZsO F γ)

/-- **HALL-BLK (leaf)**: at every surviving term of every capped shell, every witness that `OwnOK` admits
for a row of the record of `selY k (clsW pr zs ps)` has a nonempty own block (a sample coordinate of the
key's cube). Independent of the Hall data. -/
def BlkNeW : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ v : Fin (recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.length, ∀ o : OwnW,
          OwnOK G (recY F γ k (clsW F γ pr zs ps) L ω j i t τ)
            ((recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.get v) o →
          (blkS F γ L (key F γ ω L j i) o).Nonempty

/-- **HALL-DIM (leaf; CP2-B (8.3), `C_R = 3K_Q + 1`)**: every admissible witness's own block has at most
`C_R · max(1, tag)` coordinates. Independent of the Hall data. -/
def BlkDimW : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ v : Fin (recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.length, ∀ o : OwnW,
          OwnOK G (recY F γ k (clsW F γ pr zs ps) L ω j i t τ)
            ((recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.get v) o →
          ((blkS F γ L (key F γ ω L j i) o).card : ℝ) ≤ (kOf T2 F γ).CR * max 1 (tagW F γ o : ℝ)

/-- **HALL-TAGS (leaf; CP2-B (8.6), (2.3): `C_Σ = G_H C_G`)**: for EVERY Hall data at the components of
`csW` (at most `G_H` groups, distinct components within a group) and every admissible witness choice, the
witness tags sum to at most `C_Σ n`. -/
def TagSumW : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ H : HallD T2 F γ (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (csW F γ ω j i τ) pr.KA (tgF F γ),
          ∀ own, OwnAdm F γ L G H own →
            ((∑ v, tagW F γ (own v) : ℕ) : ℝ) ≤ (kOf T2 F γ).Csig * grade F γ ω L j i

/-- **HALL-DIST (leaf; Hall data + KC (3.9) = manuscript (77), with the spacing `δ₀`)**: Hall data exist
at which every admissible witness choice satisfies `DistLinH u v' K δ₀`. The only leaf with `∃ H`. -/
def HallDistW (u v' K δ0 : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ H : HallD T2 F γ (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (csW F γ ω j i τ) pr.KA (tgF F γ),
          ∀ own, OwnAdm F γ L G H own → DistLinH F γ L (key F γ ω L j i) G H own u v' K δ0

variable {F γ cut T2 G k pr zs ps}

/-- **`HallSlotsW` from its four leaves.** -/
theorem hallSlotsW_of_leaves {u v' K δ0 : ℝ} (hB : BlkNeW F γ cut G k pr zs ps)
    (hD : BlkDimW F γ cut T2 G k pr zs ps) (hT : TagSumW F γ cut T2 G k pr zs ps)
    (hH : HallDistW F γ cut T2 G k pr zs ps u v' K δ0) :
    HallSlotsW F γ cut T2 G k pr zs ps u v' K δ0 := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨H, hH'⟩ := hH L ω j i t hf τ hτ hne
  refine ⟨H, fun own hown => ⟨fun v => hB L ω j i t hf τ hτ hne v (own v) (hown v).1,
    hT L ω j i t hf τ hτ hne H own hown, fun v => hD L ω j i t hf τ hτ hne v (own v) (hown v).1,
    hH' own hown⟩⟩

end HallLeaves

/-! ## 2. The zero-span clause is free at `zs := False` -/

section Zspan
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts} {pr : ClsPar}

/-- The oracle that is never true. -/
def zsNone (F : RuleFam) (γ : ℝ) : ZsO F γ := fun _ _ _ _ _ _ _ => False

/-- **The zero-span clause holds at `zs := False`** (for every `ps`, `pr`, cut and constants with
nonnegative budgets): `clsW` then never says `zspan`. Its content is what the thin clause needs from it. -/
theorem budZspan_zsNone (ps : ZsO F γ)
    (hB : 0 ≤ 4 * k.Cch * k.q0 ∧ 0 ≤ 2 * k.CA * k.CG ∧ 0 ≤ 8 * k.Cθ ∧ 0 ≤ k.Bsh) :
    BudZspanR F γ cut k (clsW F γ pr (zsNone F γ) ps) := by
  refine QPClsWin.budR_of_never cut k _ .zspan hB ?_ (by decide)
  intro L ω j i t τ σ h
  change clsNW _ _ _ _ False _ _ _ _ = some .zspan at h
  unfold clsNW at h
  split_ifs at h <;> simp_all

end Zspan

/-! ## 3. The reduced package at a constant record -/

section Pkg
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The class package without the unread fields** (`ClsInputsEg` minus `ActWinR`, `TagNodupR`). -/
def ClsInputsCg (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) : Prop :=
  ∃ KA p' : ℝ, 0 ≤ KA ∧
    BoxGdRU (F3g Crec P QUConst.qStar) γ (prPaper KA p') ∧
    ∃ zs ps : ZsO (F3g Crec P QUConst.qStar) γ,
      ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
        (prPaper KA p') zs ps ∧
      PivSafeE (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G (QPBXY.kTg Crec)
        (prPaper KA p') zs ps ∧
      HallSlotsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
        (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ)

/-- **The frozen leaves** of the class package at one choice of `K_A, p', zs, ps` (cut `cutYO (2/3)`,
constants `kTg`, parameters `prPaper K_A p'`, frozen distance constants). -/
structure ClsLeavesg (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) (KA p' : ℝ)
    (zs ps : ZsO (F3g Crec P QUConst.qStar) γ) : Prop where
  /-- radius (pivot fields, `QRYCPiv`) -/
  ka : QPDRP9.cQneed (F3g Crec P QUConst.qStar) ≤ KA
  /-- M7 zero span (55) -/
  zspan : BudZspanR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs ps)
  /-- M7 prebirth (57) -/
  preb : BudPrebR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs ps)
  /-- M7 thin (56) -/
  thin : BudThinR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs ps)
  /-- M7 `P_*` -/
  pstar : BudPstarR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs ps)
  /-- M7 short (8.4)–(8.5) -/
  short : BudShortR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs ps)
  /-- M9 nonempty blocks -/
  blk : BlkNeW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G (QPBXY.kTg Crec)
    (prPaper KA p') zs ps
  /-- M9 block dimension -/
  dim : BlkDimW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
    (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
  /-- M9 tag sum -/
  tags : TagSumW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
    (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
  /-- M9 Hall data with the linear distance bound -/
  dist : HallDistW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
    (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
    (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ)

end Pkg

section PkgThm
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The old package implies the reduced one** (projection). -/
theorem clsInputsCg_of_Eg {P : DisorderLaw} {γ : ℝ} {G : DRGeoP} (h : ClsInputsEg Crec P γ G) :
    ClsInputsCg Crec P γ G := by
  obtain ⟨KA, p', hK, hb, -, -, zs, ps, hc, hs, hh⟩ := h
  exact ⟨KA, p', hK, hb, zs, ps, hc, hs, hh⟩

/-- **`ClsInputsRg` (pivot fields discharged) implies the reduced package** at the spine's geometries. -/
theorem clsInputsCg_of_Rg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : ClsInputsRg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι)) :
    ClsInputsCg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι) :=
  clsInputsCg_of_Eg (clsInputsEg_of_Rg hγ ι h)

/-- **The reduced package from the frozen leaves** (pivot fields by `QRYCPiv`, Hall by
`hallSlotsW_of_leaves`). -/
theorem clsInputsCg_of_leaves {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : ∃ KA p' zs ps, ClsLeavesg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι) KA p' zs ps) :
    ClsInputsCg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι) := by
  obtain ⟨KA, p', zs, ps, hl⟩ := h
  have hK0 : 0 ≤ KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hl.ka
  exact ⟨KA, p', hK0, boxGdRU_F3g hγ hl.ka p', zs, ps,
    ⟨hl.zspan, hl.preb, hl.thin, hl.pstar, hl.short⟩,
    pivSafeE_F3g hγ _ _ (prPaper KA p') hl.ka zs ps,
    hallSlotsW_of_leaves hl.blk hl.dim hl.tags hl.dist⟩

/-- **`YSlotsR` from the reduced package** (generic `QPPiv9b.ySlotsR_of_clsInputsEg` without the unread
fields). -/
theorem ySlotsR_of_clsInputsCg (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {G : DRGeoP} (h : ClsInputsCg Crec P γ G) :
    ∃ cls : YClassR (F3g Crec P QUConst.qStar) γ,
      YSlotsR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (T3g Crec P QUConst.qStar) G (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls)
        (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) := by
  obtain ⟨KA, p', hKA, hBox, zs, ps, hBud, hS, hH⟩ := h
  exact ⟨clsW _ γ (prPaper KA p') zs ps,
    ySlotsR_of_completeW (clsBudgets_of_W hBud) (gradePosR_F3g P QUConst.qStar hγ _)
      (clsCompleteW_ofEg hγ hKA hBox hS) hH⟩

end PkgThm

/-! ## 4. The distance leaf with a chosen witness (narrowest form the consumer reads) -/

section DistC
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (G : DRGeoP) (k : YConsts)
  (pr : ClsPar) (zs ps : ZsO F γ)

/-- Every row of the record of `selY k (clsW pr zs ps)` has, on each side, an `OwnOK` witness inside the
endpoint component (what completeness gives, `wit_of_budgets`). -/
def WitAll {L : ℕ} (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (τ : CLEx L) : Prop :=
  ∀ (v : Fin (recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.length) (s : Bool), ∃ o,
    OwnOK G (recY F γ k (clsW F γ pr zs ps) L ω j i t τ)
        ((recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.get v) o ∧
      InCompW F γ L (Reg (csW F γ ω j i τ) pr.KA (tgF F γ)
        (endS ((recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.get v) s)) o

/-- **HALL-DIST, chosen-witness form (leaf)**: where every row has witnesses on both sides, Hall data AND
one admissible witness choice exist with `DistLinH u v' K δ₀`. Weaker than `HallDistW` (`hallDistCW_of_W`):
`YSlotsR` builds its slots from ONE witness choice, so the adversarial `∀ own` of `HallSlotsW` is not
needed; the prover may pick, e.g., the endpoint itself as free witness and the live least-clock candidate
as core witness. -/
def HallDistCW (u v' K δ0 : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        WitAll F γ G k pr zs ps ω j i t τ →
        ∃ H : HallD T2 F γ (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (csW F γ ω j i τ) pr.KA (tgF F γ),
          ∃ own, OwnAdm F γ L G H own ∧ DistLinH F γ L (key F γ ω L j i) G H own u v' K δ0

variable {F γ cut T2 G k pr zs ps}

/-- The `∀ own` form implies the chosen-witness form. -/
theorem hallDistCW_of_W {u v' K δ0 : ℝ} (h : HallDistW F γ cut T2 G k pr zs ps u v' K δ0) :
    HallDistCW F γ cut T2 G k pr zs ps u v' K δ0 := by
  intro L ω j i t hf τ hτ hne hw
  obtain ⟨H, hH⟩ := h L ω j i t hf τ hτ hne
  choose own hown using fun v => hw v (H.side v)
  exact ⟨H, own, hown, hH own hown⟩

/-- **Witnesses from the budgets and completeness** (the `hw` step of `QPClsWin.ySlotsR_of_completeW`). -/
theorem wit_of_budgets (hBud : ClsBudgetsW F γ cut k pr zs ps) (hGP : GradePosR F γ cut)
    (hC : ClsCompleteW F γ cut G k pr zs ps) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0) : WitAll F γ G k pr zs ps ω j i t τ := by
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := clsBudgets_of_W hBud
  intro v s
  obtain ⟨x, hx, hxr, hsel⟩ := rec_row_tagged hτ (List.get_mem _ v)
  have hnone := (selY_keep_iff F γ cut k _ hO hZ hP hT hS hSh hf hτ hne x.1).mp hsel
  have := hC L ω j i t hf τ hτ hne x hx (hGP L ω j i t hf τ hτ hne x hx) hnone s
  rw [hxr] at this
  exact this

/-- **`YSlotsR` from the leaves of the chosen-witness route**: budgets + completeness give the witnesses,
`HallDistCW` the Hall data and one choice, `BlkNeW`/`BlkDimW`/`TagSumW` the remaining slot fields. -/
theorem ySlotsR_of_leavesC {u v' K δ0 : ℝ} (hBud : ClsBudgetsW F γ cut k pr zs ps) (hGP : GradePosR F γ cut)
    (hC : ClsCompleteW F γ cut G k pr zs ps) (hB : BlkNeW F γ cut G k pr zs ps)
    (hD : BlkDimW F γ cut T2 G k pr zs ps) (hT : TagSumW F γ cut T2 G k pr zs ps)
    (hH : HallDistCW F γ cut T2 G k pr zs ps u v' K δ0) :
    YSlotsR F γ cut T2 G (selY F γ k (clsW F γ pr zs ps)) u v' K δ0 := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨H, own, hown, hDL⟩ := hH L ω j i t hf τ hτ hne (wit_of_budgets hBud hGP hC hf hτ hne)
  have hne' := fun v => hB L ω j i t hf τ hτ hne v (own v) (hown v).1
  have htag := hT L ω j i t hf τ hτ hne H own hown
  have hdim := fun v => hD L ω j i t hf τ hτ hne v (own v) (hown v).1
  exact ⟨mkSlotsG H own hown hne' htag hdim, distLin_mkSlotsG H own hown hne' htag hdim hDL⟩

end DistC

/-! ## 5. The narrowest class field and its frozen leaves at a constant record -/

section Slots
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The class field the consumer actually reads**: some Y classification whose guarded selection has
`YSlotsR` at the frozen constants (`QRYS.selInputsCGS_spineIEg` uses nothing else from `ClsInputsEg`). -/
def ClsSlotsg (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) : Prop :=
  ∃ cls : YClassR (F3g Crec P QUConst.qStar) γ,
    YSlotsR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) G (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls)
      (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ)

/-- **The frozen leaves, chosen-witness route** (the work order's targets): radius, the five M7 budget
clauses, and the four M9 slot leaves with `HallDistCW` in place of `HallDistW`. -/
structure ClsLeavesCg (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) (KA p' : ℝ)
    (zs ps : ZsO (F3g Crec P QUConst.qStar) γ) : Prop where
  ka : QPDRP9.cQneed (F3g Crec P QUConst.qStar) ≤ KA
  bud : ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
    (prPaper KA p') zs ps
  blk : BlkNeW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G (QPBXY.kTg Crec)
    (prPaper KA p') zs ps
  dim : BlkDimW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
    (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
  tags : TagSumW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
    (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
  dist : HallDistCW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
    (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
    (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ)

end Slots

section SlotsThm
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The class field from the chosen-witness leaves** (pivot fields by `QRYCPiv`). -/
theorem clsSlotsg_of_leavesC {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : ∃ KA p' zs ps, ClsLeavesCg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι) KA p' zs ps) :
    ClsSlotsg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι) := by
  obtain ⟨KA, p', zs, ps, hl⟩ := h
  have hK0 : 0 ≤ KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hl.ka
  exact ⟨_, ySlotsR_of_leavesC hl.bud (gradePosR_F3g P QUConst.qStar hγ _)
    (clsCompleteW_ofEg hγ hK0 (boxGdRU_F3g hγ hl.ka p') (pivSafeE_F3g hγ _ _ (prPaper KA p') hl.ka zs ps))
    hl.blk hl.dim hl.tags hl.dist⟩

/-- The ∀-witness leaves imply the chosen-witness leaves. -/
theorem clsLeavesCg_of_g {P : DisorderLaw} {γ : ℝ} {G : DRGeoP} {KA p' : ℝ}
    {zs ps : ZsO (F3g Crec P QUConst.qStar) γ} (h : ClsLeavesg Crec P γ G KA p' zs ps) :
    ClsLeavesCg Crec P γ G KA p' zs ps :=
  ⟨h.ka, ⟨h.zspan, h.preb, h.thin, h.pstar, h.short⟩, h.blk, h.dim, h.tags, hallDistCW_of_W h.dist⟩

/-- The reduced package implies the class field. -/
theorem clsSlotsg_of_Cg (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {G : DRGeoP}
    (h : ClsInputsCg Crec P γ G) : ClsSlotsg Crec P γ G :=
  ySlotsR_of_clsInputsCg P hγ h

end SlotsThm

end QRYC
