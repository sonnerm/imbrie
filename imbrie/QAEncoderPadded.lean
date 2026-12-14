import imbrie.QAEncoderBirth
import imbrie.QPT2Cover

/-! # A uniform price for rotation neighbourhoods

Enlarge every newborn interval by 324 times its scale on both sides.
The old cores are still separated, and the whole expanded runs that
reach the root cost at most 1089 per grade across all clocks. A single
changed site can therefore pay for a whole nearby connector hull.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.RS QPT2Cover

namespace QAEncoder.Padded
variable {L : ℕ}

def wide (s : ℕ) : ℕ := 324 * QPConstEx.parT.a (s+1)

def pad (r : ℕ) (N : Finset (Fin L)) : Finset (Fin L) :=
  univ.filter fun z => ∃ x ∈ N, (x.val : ℤ) - r ≤ z.val ∧ (z.val : ℤ) ≤ x.val + (r : ℤ)

def band (s : ℕ) (N W : Finset (Fin L)) : Finset ℤ :=
  QPBXT.img (QPBXEncFChk.runsMeet (pad (wide s) N) W)

theorem band_mem {s : ℕ} {x z : Fin L} {N W : Finset (Fin L)} (hx : x ∈ N) (hw : x ∈ W)
    (h₁ : (x.val : ℤ) - wide s ≤ z.val) (h₂ : (z.val : ℤ) ≤ x.val + (wide s : ℤ)) :
    (z.val : ℤ) ∈ band s N W := by
  have hx' : x ∈ pad (wide s) N := mem_filter.mpr ⟨mem_univ _,x,hx,by omega,by omega⟩
  refine QPBXBitsGeo.mem_img'.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _, x,hx,h₁,h₂⟩,x,mem_inter.mpr ⟨hw,hx'⟩,?_⟩,rfl⟩
  intro y hy hy'
  let i : Fin L := ⟨y.toNat, by omega⟩
  exact QPBXBitsGeo.mem_img'.mpr ⟨i,mem_filter.mpr
    ⟨mem_univ _,x,hx,by dsimp [i]; omega,by dsimp [i]; omega⟩,by dsimp [i]; omega⟩

private def expand (r : ℕ) (p : PP.Core) : PP.Core :=
  { p with guard := ⟨p.guard.lo - r,p.guard.hi + r,by have := p.guard.le; omega⟩ }

private theorem cover {N : Finset (Fin L)} {S : Finset PP.Core}
    (hN : N = S.biUnion fun p => clip L p.guard) (r : ℕ) :
    pad r N ⊆ (S.image (expand r)).biUnion (fun p => clip L p.guard) := by
  intro z hz
  obtain ⟨_,x,hx,h₁,h₂⟩ := mem_filter.mp hz
  rw [hN] at hx
  obtain ⟨p,hp,hh⟩ := mem_biUnion.mp hx
  obtain ⟨h₃,h₄⟩ := mem_clip.mp hh
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ hp,mem_clip.mpr ?_⟩
  simp only [expand]
  omega

private theorem bounds {s : ℕ} {S : Finset PP.Core}
    (hs : ∀ p ∈ S, p.iv.Sub p.guard ∧
      (p.guard.len : ℝ) ≤ 216 * (QPConstEx.parT.a (s+1) : ℝ)) :
    ∀ p ∈ S.image (expand (wide s)), p.iv.Sub p.guard ∧
      (p.guard.len : ℝ) ≤ 864 * (QPConstEx.parT.a (s+1) : ℝ) := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hs u hu
  constructor
  · simp only [expand,PP.Iv.Sub]
    omega
  · have he : (expand (wide s) u).guard.len = u.guard.len + 2 * wide s := by
      have := u.guard.le
      simp only [expand,PP.Iv.len]
      omega
    rw [he,wide]
    push_cast
    linarith

private theorem distinct {r : ℕ} {S : Finset PP.Core} {g : ℝ}
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → g < (p.iv.gap q.iv : ℝ)) :
    ∀ p ∈ S.image (expand r), ∀ q ∈ S.image (expand r), p ≠ q → g < (p.iv.gap q.iv : ℝ) := by
  intro p hp q hq hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  exact h u hu v hv (fun he => hne (congrArg _ he))

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
local notation "F" => (QXFinal3.F3g Crec) P q

private theorem single (hγ : (F).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (s : ℕ) (W : Finset (Fin L)) :
    let b := (QPConstEx.parT.a (s+1) : ℝ)
    ((band s (QPBXEncF.newCells F γ ω L s) W).card : ℝ) ≤
      4 * (216 * b) + 4 * ((216/10^16:ℝ) * b^(-(3:ℝ)/10)) * (QPBXT.ivOf W).len +
        16 * ((2*216^2/10^16:ℝ) * b^((7:ℝ)/10)) := by
  intro b
  obtain ⟨S,hN,hs,hsep⟩ := QPLiveMBornGeom.birth_family_F3_exactg hγ hω L s
  have hb : 1 ≤ b := by dsimp only [b]; exact_mod_cast (show 1 ≤ QPConstEx.parT.a (s+1) from QPConstEx.parT.a_pos _)
  have hn : 0 < b := by linarith
  have hpow : b ≤ b^(13/10:ℝ) := by
    calc b = b^(1:ℝ) := (Real.rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have hg : 0 < (10^16:ℝ) * b^(13/10:ℝ) := by positivity
  have hw : 2 * (864 * b) ≤ (10^16:ℝ) * b^(13/10:ℝ) := by linarith
  have hh := QPLiveM.runsMeet_pack (U := W) (by positivity : 0 ≤ 864 * b) hg hw
    (cover hN (wide s)) (bounds hs) (distinct hsep)
  have he₁ : b / b^(13/10:ℝ) = b^(-(3:ℝ)/10) := by
    rw [show (-(3:ℝ)/10) = 1 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_one]
  have he₂ : b^2 / b^(13/10:ℝ) = b^((7:ℝ)/10) := by
    rw [show ((7:ℝ)/10) = 2 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_two]
  have hc (A : Finset (Fin L)) : (QPBXT.img A).card ≤ A.card := by
    have hi : QPBXT.img A = A.image (fun x : Fin L => (x.val : ℤ)) := by
      ext z
      exact QPBXBitsGeo.mem_img'.trans mem_image.symm
    rw [hi]
    exact card_image_le
  refine ((Nat.cast_le.mpr (hc _)).trans hh).trans_eq ?_
  rw [← he₁,← he₂]
  ring

theorem total (hγ : (F).InRange γ) {ω : Disorder} (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (hf : CapFail F γ L ω j i t) :
    ∑ s ∈ range j, (band s (QPBXEncF.newCells F γ ω L s)
      (QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t))).card ≤ 1089 * grade F γ ω L j i := by
  let W := QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)
  have ht := sum_le_sum (fun s (_ : s ∈ range j) => single hγ hf.1 s W)
  simp only [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at ht
  have hm : (QPConstEx.parT.a j : ℝ) ≤ QPConstEx.parT.a (j+1) := by
    exact_mod_cast (QPConstEx.aT_lt_succ j).le
  have hw : ((QPBXT.ivOf W).len : ℝ) ≤ 549 * grade F γ ω L j i := QPLiveM.rootWinR_F3_549g hγ L ω j i t hf
  have hn := mul_le_mul_of_nonneg_right (QPLiveMBornSum.sum_negative j)
    (show 0 ≤ ((QPBXT.ivOf W).len : ℝ) from Nat.cast_nonneg _)
  have h := QXFinal.legal_X P.densityBound hγ
  have hgr := scale_le_grade h hf.1 hf.2.2.1
  have he : CD.scale (key F γ ω L j i) = ((F).P γ).a (j + 1) := rfl
  rw [he,h.sched.a] at hgr
  have hs : (QPConstEx.parT.a (j+1) : ℝ) ≤ grade F γ ω L j i := by exact_mod_cast hgr
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  have hp := QPLiveMBornSum.sum_positive j
  have hg := guard_sum j
  rw [← mul_sum] at hp hn hg
  linarith only [ht,hw,hm,hs,hp,hn,hg,Nat.cast_nonneg (α := ℝ) (grade F γ ω L j i)]

end QAEncoder.Padded
