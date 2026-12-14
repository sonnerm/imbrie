import imbrie.QPBXTCCertP
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QRLEFactsR2
import imbrie.QRLEFactsR
import imbrie.QRM11L

/-! # QRLEFactsRadPf · proof of `hlfRad_of` (RAD from GUARDLEN, PADARITH, A0) -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX.RS PX.RP QPRun

namespace QRLE
open QPBXTCCertP QPT2Cat QRM11L

/-- The filtered intermediate state of clock `j` has PX clock `j + 1`. -/
theorem zS_k (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (j : ℕ) :
    (zS T F γ L e c ω j).st.k = j + 1 := by
  unfold zS
  rw [zst_mSide]
  show (runD T F γ L e c ω j).Y.st.k = j + 1
  unfold runD
  rw [QPRLBox.clock_wRunC]
  have h1 : (startD T F γ L e c ω).st.k = 1 := rfl
  omega

/-- The radius of a box only reads the coordinates of the box. -/
theorem radius_congr_of_agreeOn {Q : Birth.Geometry.Ival} {ω ω' : Disorder}
    (h : Birth.Records.AgreeOn Q ω ω') : Birth.Records.radius Q ω = Birth.Records.radius Q ω' := by
  unfold Birth.Records.radius
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hm : Q.Mem x := by
      simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc] at hx
      exact hx
    rw [(h.1 x hm).1, (h.1 x hm).2]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [h.2 k hk.1 hk.2]

/-- `AgreeOn` from the sites and the left bond lying in a set where the disorders agree. -/
theorem agreeOn_of {Q : Birth.Geometry.Ival} {ω ω' : Disorder} {B : Finset ℤ}
    (hs : Q.sites ⊆ B) (hf : ∀ z ∈ B, ω.1 z = ω'.1 z ∧ ω.2.1 z = ω'.2.1 z ∧ ω.2.2 z = ω'.2.2 z)
    (h0 : (0 : ℤ) ∈ B → ω.2.2 (-1) = ω'.2.2 (-1))
    (hl : Q.lo - 1 ∈ B ∨ Q.lo = 0) : Birth.Records.AgreeOn Q ω ω' := by
  have hmem : ∀ x, Q.lo ≤ x → x ≤ Q.hi → x ∈ B := fun x h1 h2 =>
    hs (by simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc]; exact ⟨h1, h2⟩)
  have hlo : Q.lo ≤ Q.hi := by simp [Birth.Geometry.Ival.hi]
  refine ⟨fun x hx => ?_, fun k h1 h2 => ?_⟩
  · have := hf x (hmem x hx.1 hx.2)
    exact ⟨this.1, this.2.1⟩
  · show ω.2.2 k = ω'.2.2 k
    by_cases hk : Q.lo ≤ k
    · exact (hf k (hmem k hk h2)).2.2
    · have hk' : k = Q.lo - 1 := by omega
      subst hk'
      rcases hl with hl | hl
      · exact (hf _ hl).2.2
      · have : Q.lo - 1 = -1 := by omega
        rw [this]
        exact h0 (by have := hmem Q.lo le_rfl hlo; rwa [hl] at this)

/-- Pure arithmetic of the box inclusion. -/
theorem box_arith {L R g A : ℕ} {bS sS Bq : PP.Iv} {p : ℤ} (hh : 0 ≤ bS.hi) (hp0 : 0 ≤ p) (hpL : p < L)
    (hB : sS.lo ≤ Bq.lo ∧ Bq.hi ≤ sS.hi) (hpc : Bq.lo ≤ p ∧ p ≤ Bq.hi)
    (hg : (sS.hi - sS.lo + 1).toNat ≤ g) (hPA : R + g ≤ A)
    (hpb : p ∈ (boxOf 0 L bS (A - (R + g))).sites) :
    (boxOf 0 L sS R).sites ⊆ (boxOf 0 L bS A).sites ∧
      ((boxOf 0 L sS R).lo - 1 ∈ (boxOf 0 L bS A).sites ∨ (boxOf 0 L sS R).lo = 0) := by
  have hL : 0 < L := by omega
  have hlo := (Finset.mem_Icc.mp hpb).1
  rw [QPKeys.boxOf_lo, max_le_iff] at hlo
  rw [QPDRO1.mem_boxOf hL (by omega) (by omega), max_le_iff, le_min_iff] at hpb
  have hb (y : ℤ) := QPDRO1.mem_boxOf (J := bS) (r := A) (y := y) hL (by omega) (by omega)
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [QPDRO1.mem_boxOf hL (by omega) (by omega), max_le_iff, le_min_iff] at hx
    rw [hb, max_le_iff, le_min_iff]
    omega
  · rw [hb, QPKeys.boxOf_lo, max_le_iff, le_min_iff]
    omega

/-- **RAD from GUARDLEN, PADARITH, A0** (the birth box of `q` lies in `bbox b`, with its left bond). -/
theorem hlfRad_of {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ}
    {e : CD.Key} {n : ℕ} {c : T2Class}
    (hlen : HLFGuardLenStmt T F γ G C dstar L e n c) (hpad : PadArith F γ)
    (ha0 : HLFA0Stmt T F γ G C dstar L e n c) (hleft : HLFGuardLeftStmt T F γ G C dstar L e n c) :
    HLFRadStmt T F γ G C dstar L e n c := by
  intro P hP v bv hcore b hb hlt hsub ω ω' hag j hj q hq hne
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  have hA0 := ha0 P hP v bv hcore b hb hlt hsub β hβ
  have hh := hleft P hP v bv hcore b hb hlt hsub
  have hne0 : (clip L β.B).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, (Finset.mem_inter.mp hp).1⟩
  have hGL := hlen P hP v bv hcore b hb hlt hsub j hj _ hq hne0
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpc, hpK⟩ := Finset.mem_inter.mp hp
  rw [mem_clip] at hpc
  simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and] at hpK
  obtain ⟨hjk, hpK, -⟩ := hpK
  have hpb := hpK (j + 1) le_rfl
  have hjb : j < b.k := by omega
  have hPA := hpad j b.k hjb
  have hBsub := hA0.2
  simp only [PP.Iv.Sub] at hBsub
  simp only [PP.Iv.len] at hGL
  dsimp only at hGL hpc
  have hpb' : (p : ℤ) ∈ (boxOf 0 L b.S (padB F γ (b.k + 1) - (padB F γ (j + 1) + QUGSep.gk F.par j))).sites := by
    have := hpb
    simp only [ballS, Finset.mem_filter, Finset.mem_univ, true_and, rK, Nat.sub_sub] at this
    exact this
  obtain ⟨hsub1, hl1⟩ := box_arith (L := L) hh (Int.natCast_nonneg _) (by exact_mod_cast p.isLt) hBsub hpc
    hGL hPA hpb'
  rw [zS_k, zS_k]
  show rad ω (boxOf 0 L β.S (padB F γ (j + 1))) = rad ω' (boxOf 0 L β.S (padB F γ (j + 1)))
  have hbb : QUBxRowsRef.bbox F γ L b.k b.S = (boxOf 0 L b.S (padB F γ (b.k + 1))).sites := rfl
  unfold rad
  refine radius_congr_of_agreeOn (agreeOn_of (B := QUBxRowsRef.bbox F γ L b.k b.S) ?_ hag.1 hag.2 ?_)
  · rw [hbb]; exact hsub1
  · rw [hbb]; exact hl1

end QRLE
