import imbrie.QRYC
import imbrie.QPS3bCollar
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTCCertY
import imbrie.QPGeoFzDef
import imbrie.QXFinal3

/-! # QRYCDim · `BlkDimW` at F3 (item Y7)

Log: `QR_YC_log.md` (section Y7). New file; no existing file edited.
Core block `≤ 3(|S| + 2 pad)`, `|S| ≤ 216 a`, `pad = 12355 a + reach + 3` with the SHARP reach
`reach(k+1) ≤ 12358 (10/7) a_{k+1}` (geometric sum from `17 a_i ≤ 10 a_{i+1}`), total `≤ 180745 a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX.RP QPT2Cat QPT2Cover QXFinal3

namespace QRYCDim

open QPBXTCCertY QPGeoFz

/-- Geometric partial sums: `7 Σ_{k0 ≤ i < m} a_i ≤ 10 a_m` when `17 a_i ≤ 10 a_{i+1}`. -/
theorem geom_sum (a : ℕ → ℝ) (k0 : ℕ) (h0 : ∀ i, 0 ≤ a i) (h : ∀ i, 17 * a i ≤ 10 * a (i + 1))
    (m : ℕ) : 7 * ∑ i ∈ Finset.Ico k0 m, a i ≤ 10 * a m := by
  induction m with
  | zero => simp; linarith [h0 0]
  | succ m ih =>
    by_cases hm : k0 ≤ m
    · rw [Finset.sum_Ico_succ_top hm]
      linarith [h m, h0 m]
    · have : Finset.Ico k0 (m + 1) = ∅ := by
        ext x; simp; omega
      rw [this]; simp; linarith [h0 (m + 1)]

theorem card_blkS_core (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (b : PX.FH.BirthRec) :
    (blkS F γ L e (.core b)).card ≤ 3 * (QUBxRowsRef.bbox F γ L b.k b.S).card + 1 := by
  -- the block is the sites of the box (`3` channels each) plus, after repair R1, the left boundary bond
  have hsplit : blkS F γ L e (.core b) ⊆
      (Finset.univ.filter fun k : crd (QuC e) => k.1.1 ∈ QUBxRowsRef.bbox F γ L b.k b.S) ∪
        (Finset.univ.filter fun k : crd (QuC e) => k.1 = ((-1 : ℤ), 2)) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rcases hk' with h | ⟨h, -⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h : (Finset.univ.filter fun k : crd (QuC e) => k.1.1 ∈ QUBxRowsRef.bbox F γ L b.k b.S).card ≤
      ((QUBxRowsRef.bbox F γ L b.k b.S) ×ˢ (Finset.univ : Finset (Fin 3))).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.1) ?_ ?_
    · intro c hc
      have hc' := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe, Set.mem_univ,
        and_true]
      exact hc'
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h1 : (Finset.univ.filter fun k : crd (QuC e) => k.1 = ((-1 : ℤ), 2)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => Subtype.ext ?_
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  omega

theorem bbox_card_le (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (b : PX.FH.BirthRec) :
    (QUBxRowsRef.bbox F γ L b.k b.S).card ≤ b.S.len + 2 * padK F γ b.k := by
  have e : I1WRun.boxS F.bp (F.P γ) 0 L (b.k + 1) b.S = boxOf 0 L b.S (padK F γ b.k) := rfl
  unfold QUBxRowsRef.bbox
  rw [e]
  have h1 := QPDRP9.len_boxOf_le 0 L b.S (padK F γ b.k)
  generalize boxOf 0 L b.S (padK F γ b.k) = I at h1 ⊢
  simp only [Birth.Geometry.Ival.sites, Int.card_Icc, Birth.Geometry.Ival.hi,
    Birth.Geometry.Ival.len] at h1 ⊢
  omega

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- The sharp pad at F3: `pad ≤ (12355 + 12358·10/7) a_{k+1} + 3`. -/
theorem pad_sharp (k : ℕ) :
    ((padK (F3g Crec P q) γ k : ℕ) : ℝ) ≤
      (12355 + 12358 * (10 / 7)) * ((F3g Crec P q).par.a (k + 1) : ℝ) + 3 := by
  let F := F3g Crec P q
  have hPa : (F.P γ).a (k + 1) = F.par.a (k + 1) := rfl
  have hsum := geom_sum (fun i => (F.par.a i : ℝ)) F.bp.k0 (fun i => Nat.cast_nonneg _)
    (fun i => by
      have := F.par.lo_ratio i
      have e : F.par.qm = 17 / 10 := rfl
      rw [e] at this
      linarith) (k + 1)
  have hreach : ((PX.RP.reach F.bp (F.P γ) (k + 1) : ℕ) : ℝ) ≤
      12358 * (10 / 7) * (F.par.a (k + 1) : ℝ) := by
    unfold PX.RP.reach
    push_cast
    rw [← Finset.mul_sum]
    have e : ((F.bp.Cinv : ℝ) + F.bp.Kcmp + 3) = 12358 := by
      have e1 : (F.bp.Kcmp : ℝ) = 12145 := rfl
      have e2 : (F.bp.Cinv : ℝ) = 210 := rfl
      rw [e1, e2]; norm_num
    have hs : ∑ i ∈ Finset.Ico F.bp.k0 (k + 1), ((F.P γ).a i : ℝ) =
        ∑ i ∈ Finset.Ico F.bp.k0 (k + 1), (F.par.a i : ℝ) := rfl
    rw [e, hs]
    linarith
  unfold padK
  rw [hPa]
  have e1 : (F.bp.Kcmp : ℝ) = 12145 := rfl
  have e2 : (F.bp.Cinv : ℝ) = 210 := rfl
  push_cast
  rw [e1, e2]
  linarith

theorem blkDimW_F3g (hγ : (F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (G : QPBXTCCertP.DRGeoP) (k : QUY2Erase.YConsts) (pr : QPBXTCCls.ClsPar) (zs ps : QPBXTCCls.ZsO (F3g Crec P q) γ) :
    QRYC.BlkDimW (F3g Crec P q) γ cut (T3g Crec P q) G k pr zs ps := by
  intro L ω j i t hf τ hτ hne v o hok
  have hCR : (kOf (T3g Crec P q) (F3g Crec P q) γ).CR = 180745 := by
    show QPConstEx.CRT2 = _; norm_num [QPConstEx.CRT2]
  rw [hCR]
  cases o with
  | free s =>
    have h1 : ((blkS (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) (.free s)).card : ℝ) ≤ 1 := by
      exact_mod_cast card_blkS_free _ γ L _ s
    have h2 := le_max_left (1 : ℝ) (tagW (F3g Crec P q) γ (.free s) : ℝ)
    linarith
  | core b =>
    have hb := (QPS3b.mem_piv_recC_any (F := F3g Crec P q) (γ := γ) hok.1).1
    have hL := QXFinal.legal_X P.densityBound hγ
    have hfacts := QPBX.rec_facts hL hf.1 L j _ b hb
    have hS : (b.S.len : ℝ) ≤ 216 * ((F3g Crec P q).par.a (b.k + 1) : ℝ) := by
      have h1 : (b.S.len : ℝ) ≤ (QPBX.gG (F3g Crec P q).par b.k : ℝ) := by exact_mod_cast hfacts.2.2.2.2
      exact h1.trans (by
        have := QPBX.gG_le (F3g Crec P q).par b.k
        exact this.trans (le_of_eq (by rw [QRYC.F3_Gg])))
    have ha1 : (1 : ℝ) ≤ ((F3g Crec P q).par.a (b.k + 1) : ℝ) := by
      exact_mod_cast (F3g Crec P q).par.a_pos (b.k + 1)
    have hc := card_blkS_core (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) b
    have hbb := bbox_card_le (F3g Crec P q) γ L b
    have hpad := pad_sharp (Crec := Crec) (P := P) (q := q) (γ := γ) b.k
    have hcard : ((blkS (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) (.core b)).card : ℝ) ≤
        3 * ((b.S.len : ℝ) + 2 * (padK (F3g Crec P q) γ b.k : ℝ)) + 1 := by
      have : (blkS (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) (.core b)).card ≤
          3 * (b.S.len + 2 * padK (F3g Crec P q) γ b.k) + 1 := hc.trans (by omega)
      exact_mod_cast this
    have htag : (tagW (F3g Crec P q) γ (.core b) : ℝ) = ((F3g Crec P q).par.a (b.k + 1) : ℝ) := rfl
    have hm : (((F3g Crec P q).par.a (b.k + 1) : ℕ) : ℝ) ≤ max 1 (tagW (F3g Crec P q) γ (.core b) : ℝ) := by
      rw [htag]; exact le_max_right _ _
    refine hcard.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num))
    linarith

end QRYCDim
