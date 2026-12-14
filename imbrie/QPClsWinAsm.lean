import imbrie.QPClsWin
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPBXTCCertYH

/-! # QPClsWinAsm · the outer budget at `clsW` (proved), the frozen shape `ClsBudgetsW`, the field `sel_cert`

Round of 2026-12-08. Log: `QP_CLSWIN_log.md`.

**§1 Outer (proved, every family and cut).** The root tag has clock `j`; every node below the root's
principal is a shell of an earlier step (`QUNCWin.rtp_selSh`), and the root's connectors are opaque. So
the root tag labels only the root's own rows, at most three, of grade `n`: `budOuterW`.

**§2 The frozen shape.** `ClsBudgetsW`: the five open budget clauses at `clsW` (zero span, prebirth,
thin, `P_*`, short). `clsBudgets_of_W`.

**§3 The field `sel_cert`** from `ClsBudgetsW` and the other named remainders (`selCertField_clsW`).

**§4 Sanity.** The configuration of BY 6.1 at the pure level: a core whose cell misses every footprint
but whose assignment guard covers a row. `clsN` (at `rt = none`, its value at every actual term) says
`short`; `clsNW` says `none`. A node meeting the maximal core is `pstar` under `clsNW`; the root is
`outer`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QPClsWin

open CLEx QPBXTCSel QPBXTCCertP QPBXTCCertY QPBXTCCertYC QUY2Erase
  QPBXTCCls

/-! ## 1. The outer budget -/

section Count

/-- In a list `A ++ B` whose `A`-part carries no tag `σ0`, at most `|B|` entries carry the tag `σ0`. -/
theorem card_tag_le {α β : Type} (A B : List (α × β)) (σ0 : α) (hA : ∀ x ∈ A, x.1 ≠ σ0) :
    (Finset.univ.filter fun idx : Fin (A ++ B).length => ((A ++ B).get idx).1 = σ0).card ≤ B.length := by
  have hge : ∀ idx : Fin (A ++ B).length, ((A ++ B).get idx).1 = σ0 → A.length ≤ idx.val := by
    intro idx h
    by_contra hlt
    rw [not_le] at hlt
    have e : (A ++ B).get idx = A[idx.val] := by
      rw [List.get_eq_getElem]
      exact List.getElem_append_left hlt
    exact hA _ (by rw [e]; exact List.getElem_mem hlt) h
  have hlen : (A ++ B).length = A.length + B.length := List.length_append
  calc (Finset.univ.filter fun idx : Fin (A ++ B).length => ((A ++ B).get idx).1 = σ0).card
      ≤ (Finset.range B.length).card := by
        refine Finset.card_le_card_of_injOn (fun idx => idx.val - A.length) ?_ ?_
        · intro idx hidx
          have h := hge idx (Finset.mem_filter.mp hidx).2
          have h2 := idx.2
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a ha b hb hab
          have h1 := hge a (Finset.mem_filter.mp ha).2
          have h2 := hge b (Finset.mem_filter.mp hb).2
          simp only at hab
          exact Fin.ext (by omega)
    _ = B.length := Finset.card_range _

/-- The same count for a list equal to `A ++ B`. -/
theorem card_tag_le' {α β : Type} {tl : List (α × β)} (A B : List (α × β)) (htl : tl = A ++ B) (σ0 : α)
    (hA : ∀ x ∈ A, x.1 ≠ σ0) :
    (Finset.univ.filter fun idx : Fin tl.length => (tl.get idx).1 = σ0).card ≤ B.length := by
  subst htl
  exact card_tag_le A B σ0 hA

end Count

section Outer
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ}

/-- **The root tag labels at most three tagged rows** of a term of `ltYCx` (no hypothesis). -/
theorem root_rows_le_three {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) :
    (Finset.univ.filter fun idx : Fin (tagF (F := F) (γ := γ) ω τ).length =>
      ((tagF (F := F) (γ := γ) ω τ).get idx).1 = sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t).card ≤ 3 := by
  obtain ⟨S0, z0, z0', a0, S, z, z', as, rfl, ha0, has⟩ := labelingsC_shell hτ
  -- the connectors of the root are opaque: no rows
  have hasE : ∀ k, shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL (as k)) = [] := by
    intro k
    have h := has k
    simp only [labelingsC, List.mem_singleton] at h
    rw [h]
    rfl
  have hfl : (List.ofFn fun k => shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (toL (as k))).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
    exact hasE k
  -- the nodes below the principal are shells of earlier steps
  have hclt := QPBXTCStruct.labelingsC_clt (QUNCWin.SelSh F γ ω L j) (cut L ω j i t)
    (CEx.offd ((texCAt F γ ω L j).ord i))
    (show QPBXTCStruct.RT (QUNCWin.SelSh F γ ω L j) (CEx.offd ((texCAt F γ ω L j).ord i)) from
      (QUNCWin.rtp_selSh F γ ω L j).ord i) a0 ha0
  have hall : QPBXTCRows.CAll (fun σ : SInfo L => σ.clock < j) a0 :=
    cAll_of_clt (fun σ κ0 n nums h => by
      obtain ⟨j', hj', i', t', rfl, -⟩ := h
      exact hj') a0 hclt
  -- the tagged list splits
  have htl : tagF (F := F) (γ := γ) ω (.shell (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t) 1
        (kz (F.Pr γ ω) (St F γ ω L j) i t) S0 z0 z0' a0 _ (numD (St F γ ω L j) i t) S z z' as) =
      ((shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL a0)).flatMap
          fun p => p.2.map fun h => (p.1, h)) ++
        (mtrans (QPT2RL.actRow F γ L ω) (krows (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t)
          (plusRun F γ ω L) z0 z0')).map fun h => (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t, h) := by
    show tagged _ _ (toL _) = _
    unfold tagged
    simp only [toL, shellRows, hfl, List.append_nil, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil]
  refine (card_tag_le' _ _ htl _ ?_).trans ?_
  · intro x hx hxe
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hxp
    have hc := (QPBXTCRows.shellRows_toL _ _ _ a0 hall p hp).1
    have hc' : p.1.clock = j := by
      have := congrArg SInfo.clock hxe
      exact this
    omega
  · rw [List.length_map]
    refine length_mtrans_le _ _ ?_
    simpa [krows, sinfo] using depths_length_le t

theorem effC_outer {L : ℕ} {k : YConsts} {c : Option Del} {σ : SInfo L} (h : effC k c σ = some .outer) :
    c = some .outer := by
  unfold effC at h
  split_ifs at h with h1 h2 h3
  · simp at h
  · exact h

/-- **The outer budget at `clsW` (proved; every family, cut, constants and parameters)**: the copies of
class `outer` are the root's own rows, at most three, each of grade `n`. -/
theorem budOuterW (k : YConsts) (pr : ClsPar) (zs ps : ZsO F γ) :
    BudOuterR F γ cut k (clsW F γ pr zs ps) := by
  intro L ω j i t _ τ hτ _
  have hroot : ∀ idx ∈ clsSet (tagF (F := F) (γ := γ) ω τ)
      (effF (i := i) (t := t) k (clsW F γ pr zs ps) τ) .outer,
      ((tagF (F := F) (γ := γ) ω τ).get idx).1 = sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t := by
    intro idx hidx
    have h1 : effC k (clsW F γ pr zs ps L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get idx).1)
        ((tagF (F := F) (γ := γ) ω τ).get idx).1 = some .outer := (Finset.mem_filter.mp hidx).2
    have h2 := clsNW_outer_iff.mp (effC_outer h1)
    rw [rootInfo_ltYCx hτ] at h2
    exact (Option.some.inj h2).symm
  refine ⟨?_, fun idx hidx => ?_⟩
  · refine le_trans (Finset.card_le_card fun idx hidx => ?_) (root_rows_le_three hτ)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot idx hidx⟩
  · unfold gr
    rw [hroot idx hidx]
    exact le_rfl

end Outer

/-! ## 2. The frozen shape of the budgets -/

section Shape
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (k : YConsts)

/-- **`ClsBudgetsW` (frozen; CP2-B (5.2), (6.1), (7.1), §9, (8.4)–(8.5))**: the five open budget
clauses at the repaired classification `clsW F γ pr zs ps`, each at every surviving term of every capped
shell, with the constants of `QPBXTCCertYC.Guard` at `k`:
* zero span: `PlyCert` with `B = 4 C_ch q₀` on the copies of class `zspan` (the oracle `zs`);
* prebirth: `PlyCert` with `B = 2 C_A C_G`;
* thin: `PlyCert` with `B = 8 C_θ`;
* `P_*`: `PlyCert` with `B = 1`;
* short: total grade `≤ B_sh n`.
The outer clause is proved (`budOuterW`). -/
def ClsBudgetsW (pr : ClsPar) (zs ps : ZsO F γ) : Prop :=
  BudZspanR F γ cut k (clsW F γ pr zs ps) ∧ BudPrebR F γ cut k (clsW F γ pr zs ps) ∧
    BudThinR F γ cut k (clsW F γ pr zs ps) ∧ BudPstarR F γ cut k (clsW F γ pr zs ps) ∧
    BudShortR F γ cut k (clsW F γ pr zs ps)

variable {F γ cut k}

theorem clsBudgets_of_W {pr : ClsPar} {zs ps : ZsO F γ} (h : ClsBudgetsW F γ cut k pr zs ps) :
    ClsBudgets F γ cut k (clsW F γ pr zs ps) :=
  ⟨budOuterW k pr zs ps, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **`YSlotsR` at `selY k clsW`** from `ClsBudgetsW`, the pivot statements and HALL-SLOTS, for a family
with a legal run (positive grades proved). -/
theorem ySlotsR_clsW_legal {T2 : T2Par} {G : DRGeoP} {C θ0 β' : ℝ} {K' : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K') {pr : ClsPar} {zs ps : ZsO F γ}
    {u v' K δ0 : ℝ} (hKA : 0 ≤ pr.KA) (hBud : ClsBudgetsW F γ cut k pr zs ps)
    (hB : PivBoxW F γ cut k pr zs ps) (hS : PivSafeW F γ cut G k pr zs ps) (hG : BoxGdR F γ pr)
    (hH : HallSlotsW F γ cut T2 G k pr zs ps u v' K δ0) :
    YSlotsR F γ cut T2 G (selY F γ k (clsW F γ pr zs ps)) u v' K δ0 :=
  ySlotsR_clsW hKA (clsBudgets_of_W hBud) (gradePosR_of_legal hL cut) hB hS hG hH

end Shape

/-! ## 3. The field `sel_cert` -/

section SelCert
open QPBXTCCertYH

/-- **The field `sel_cert` at `cg ≥ c₀` from the remainders at `clsW`**: per `γ`, `YThrF3C`, `K_A ≥ 0`,
`ClsBudgetsW`, `PivBoxW`, `PivSafeW`, `BoxGdR`, `HallSlotsW`, `YInertR`, `LinesPairStmtP`. Compared with
`QPBXTCCls.selCertField_cls`: the classification is the repaired one, and `GradePosR` and the outer
budget are discharged. -/
theorem selCertField_clsW (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ) (pr : ClsPar)
        (zs ps : ZsO (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧ 0 ≤ pr.KA ∧
        ClsBudgetsW (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT pr zs ps ∧
        PivBoxW (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
          QPBXY.kT pr zs ps ∧
        PivSafeW (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G
          QPBXY.kT pr zs ps ∧
        BoxGdR (QXFinal3.F3 P QUConst.qStar) γ pr ∧
        HallSlotsW (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
          (QXFinal3.T3 P QUConst.qStar) G QPBXY.kT pr zs ps u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCertField_selYC P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, pr, zs, ps, hT, hKA, hBud, hB, hS, hG, hH, hI, hL⟩ := h γ hγ
  exact ⟨G, C, dstar, βB, c0, u, v', K, δ0, clsW _ γ pr zs ps, hT,
    ySlotsR_clsW hKA (clsBudgets_of_W hBud) (gradePosR_F3 P QUConst.qStar hγ _) hB hS hG hH, hI, hL⟩

end SelCert

/-! ## 4. Sanity: the configuration of BY 6.1, and the three structural classes -/

section Sanity

/-- A core far from the row `rowS` (window `[0, 10]`): clock `2`, cell `[100, 101]`. -/
def bFar : PX.FH.BirthRec := ⟨2, ⟨100, 100, le_rfl⟩, ⟨100, 101, by norm_num⟩, ⟨100, 101, by norm_num⟩⟩

/-- Parameters with a wide assignment guard: `δ = 1/12`, `K_A = 100`, `T₀ = 200`, `p' = 2`. -/
def prFar : ClsPar := ⟨1 / 12, 100, 200, 2⟩

theorem not_meet_bFar (L : ℕ) : ¬ MeetN (nodeS L) bFar := by
  rintro ⟨x, hf, hc⟩
  have hx : (0 : ℤ) ≤ x ∧ x ≤ 10 := by
    obtain ⟨I, hI, h1, h2⟩ := hf
    simp only [nodeS, List.mem_singleton] at hI
    subst hI
    exact ⟨h1, h2⟩
  have hx' : (100 : ℤ) ≤ x := by
    rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
  omega

/-- **The old classification says `short`** in BY 6.1's configuration (at `rt = none`, its root at every
actual term): the far core's guard `[100 − 100, 101 + 100]` covers the row's left endpoint `0`, and the
node's grade `100` is below `T₀ m^{p'} = 200`. -/
theorem clsN_far (L : ℕ) :
    clsN [bFar] none [rowS] False prFar (fun _ => 1) (nodeS L) = some .short := by
  have hpre : ¬ PrebN [bFar] (nodeS L) := by
    rintro ⟨b, hb, hk, -⟩
    simp only [List.mem_singleton] at hb
    subst hb
    simp [nodeS, bFar] at hk
  have hthin : ¬ ∃ h ∈ [rowS], ThinRow prFar.δ (nodeS L).grade h := by
    rintro ⟨h, hh, ht⟩
    simp only [List.mem_singleton] at hh
    subst hh
    exact not_thin_rowS ht
  have hpst : ¬ PstarN [bFar] (none : Option (SInfo L)) (nodeS L) := by
    rintro ⟨b, hb, -⟩
    simp [pstarOf] at hb
  have hsh : ∃ h ∈ [rowS], ShortRow (coresOf [bFar] (pstarOf [bFar] (none : Option (SInfo L))))
      prFar.KA prFar.T0 prFar.p' (fun _ => 1) (nodeS L).grade h := by
    have hm : bFar ∈ coresOf [bFar] (pstarOf [bFar] (none : Option (SInfo L))) := by
      simp [coresOf, pstarOf]
    refine ⟨rowS, by simp, act_rowS_ne, false, bFar, hm, bFar, hm, ?_, Relation.EqvGen.refl _, ?_⟩
    · rw [endS_rowS_false]
      constructor <;> norm_num [prFar, bFar]
    · norm_num [prFar, nodeS]
  unfold clsN
  simp only [hpre, hthin, hpst, hsh, reduceCtorEq, ↓reduceIte]

/-- **The repaired classification says `none`** there: the far core is not selected (its cell meets no
footprint), so it has no guard and no component. -/
theorem clsNW_far (L : ℕ) :
    clsNW [bFar] none [(nodeS L, rowS)] [rowS] False False prFar (fun _ => 1) (nodeS L) = none := by
  have hsel : selCores [bFar] (none : Option (SInfo L)) [(nodeS L, rowS)] = [] := by
    unfold selCores
    rw [List.filter_eq_nil_iff]
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [decide_eq_true_eq]
    rintro (⟨ρ, hρ, -⟩ | ⟨p, hp, hm⟩)
    · simp at hρ
    · simp only [List.mem_singleton] at hp
      subst hp
      exact not_meet_bFar L hm
  rw [clsNW_none_iff]
  refine ⟨by simp, ?_, id, ?_, ?_, ?_⟩
  · rintro (⟨b, hb, hk, -⟩ | hF)
    · simp only [List.mem_singleton] at hb
      subst hb
      simp [nodeS, bFar] at hk
    · exact hF
  · intro h hh
    simp only [List.mem_singleton] at hh
    subst hh
    exact not_thin_rowS
  · rintro ⟨b, hb, -⟩
    simp [bstar, hsel] at hb
  · intro h _ hsr
    rcases hsr with ⟨_, _, b, hb, -⟩
    simp [coresW, coresOf, hsel] at hb

/-- **Outer, non-vacuous**: the root node is `outer` under `clsNW`. -/
theorem clsNW_root (L : ℕ) (H : List PX.FH.BirthRec) (tl : List (SInfo L × KRow)) (rs : List KRow)
    (pr : ClsPar) (tg : PX.FH.BirthRec → ℕ) :
    clsNW H (some (nodeS L)) tl rs False False pr tg (nodeS L) = some .outer :=
  clsNW_outer_iff.mpr rfl

/-- A core inside the row's window: clock `2`, cell `[-2, 2]`, quantum interval `[-1, 1]`
(`QPBXTCCls.b0`). A second node, of clock `5` and window `[0, 10]` but grade `101`, distinct from
the root `nodeS`. -/
def nodeT (L : ℕ) : SInfo L := ⟨5, .base, 101, 1, ∅, [⟨0, 10, by norm_num⟩], ∅⟩

theorem meet_nodeT_b0 (L : ℕ) : MeetN (nodeT L) b0 :=
  ⟨0, ⟨⟨0, 10, by norm_num⟩, by simp [nodeT], by simp [InIv]⟩, Or.inr (by simp [InIv, b0])⟩

/-- **`P_*`, non-vacuous**: with the root `nodeS` and the one core `b0`, whose cell meets the footprints,
`b0` is the maximal core and the non-root node `nodeT` (window through `b0`'s cell) is `pstar`. -/
theorem clsNW_pstar (L : ℕ) :
    clsNW [b0] (some (nodeS L)) [(nodeT L, rowS)] [rowS] False False prS (fun _ => 1) (nodeT L) =
      some .pstar := by
  have hne : (some (nodeS L) : Option (SInfo L)) ≠ some (nodeT L) := by
    intro h
    have := congrArg SInfo.grade (Option.some.inj h)
    simp [nodeS, nodeT] at this
  have hpre : ¬ (PrebN [b0] (nodeT L) ∨ False) := by
    rintro (⟨b, hb, hk, -⟩ | hF)
    · simp only [List.mem_singleton] at hb
      subst hb
      simp [nodeT, b0] at hk
    · exact hF
  have hthin : ¬ ∃ h ∈ [rowS], ThinRow prS.δ (nodeT L).grade h := by
    rintro ⟨h, hh, ht⟩
    simp only [List.mem_singleton] at hh
    subst hh
    rcases ht with he | hl
    · exact absurd he (Finset.nonempty_iff_ne_empty.mp act_rowS_ne)
    · rw [hullLen_rowS] at hl
      norm_num [prS, nodeT] at hl
  have hsel : selCores [b0] (some (nodeS L)) [(nodeT L, rowS)] = [b0] := by
    unfold selCores
    rw [List.filter_eq_self]
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [decide_eq_true_eq]
    exact Or.inr ⟨(nodeT L, rowS), by simp, meet_nodeT_b0 L⟩
  have hpst : PstarW [b0] (some (nodeS L)) [(nodeT L, rowS)] (nodeT L) := by
    refine ⟨b0, ?_, meet_nodeT_b0 L⟩
    simp [bstar, hsel]
  unfold clsNW
  simp only [hne, hpre, hthin, hpst, ↓reduceIte]

end Sanity

end QPClsWin
