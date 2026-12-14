import imbrie.QRYCDistS0
import imbrie.QRYCDistRank
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCls
import imbrie.QPGeoFzDef

/-! # QRYCDistAsm · Y1 leaf L4 (`DistAsmStmt`), proved

Log: `QR_YC_log.md` §L4. New file; consumes `QRYCDistRank` (ranks) and `QRYCDistS0` (`regOrd`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
namespace QRYCDist

open QPBXTCCertY QPBXTCCls QPGeoFz

/-- The integer orientation of a side. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

theorem sgnB_eq (b : Bool) : sgnB b = ((sg b : ℤ) : ℝ) := by cases b <;> simp [sgnB, sg]

theorem sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

/-- Counting integers strictly between `lo` and `hi`. -/
theorem count_between {ι : Type*} (M : Finset ι) (I : ι → Finset ℤ)
    (hd : ∀ l ∈ M, ∀ l' ∈ M, l ≠ l' → Disjoint (I l) (I l')) (lo hi : ℤ)
    (hs : ∀ l ∈ M, ∀ y ∈ I l, lo < y ∧ y < hi) :
    ((∑ l ∈ M, (I l).card : ℕ) : ℤ) + 1 ≤ hi - lo ∨ hi ≤ lo := by
  by_cases hlo : lo < hi
  · left
    have h1 : (M.biUnion I).card = ∑ l ∈ M, (I l).card := Finset.card_biUnion hd
    have h2 : M.biUnion I ⊆ Finset.Ioo lo hi := by
      intro y hy
      obtain ⟨l, hl, hy⟩ := Finset.mem_biUnion.mp hy
      simpa using hs l hl y hy
    have h3 := Finset.card_le_card h2
    rw [Int.card_Ioo, h1] at h3
    omega
  · right; omega

theorem ord_of_key {cs : List PX.FH.BirthRec} {KA : ℝ} {tg : PX.FH.BirthRec → ℕ} (hKA : 0 ≤ KA)
    (s : Bool) {e1 e2 : ℤ} (hlt : sg s * e1 < sg s * e2)
    (hne : Reg cs KA tg e1 ≠ Reg cs KA tg e2) :
    ∀ p ∈ Reg cs KA tg e1, ∀ q ∈ Reg cs KA tg e2, sg s * p < sg s * q := by
  intro p hp q hq
  cases s
  · simp only [sg] at hlt ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    have := regOrd cs KA tg hKA e2 e1 (by omega) hne.symm q hq p hp
    omega
  · simp only [sg] at hlt ⊢
    simp only [↓reduceIte] at hlt ⊢
    have := regOrd cs KA tg hKA e1 e2 (by omega) hne p hp q hq
    omega

theorem le_dS_real {S : Finset ℤ} (hne : S.Nonempty) (x : ℤ) (t : ℝ)
    (h : ∀ z ∈ S, t ≤ (((x - z).natAbs : ℕ) : ℝ)) : t ≤ (dS S x : ℝ) := by
  obtain ⟨z0, hz0, heq⟩ := Finset.exists_mem_eq_inf' hne (fun y => (x - y).natAbs)
  have : dS S x = (x - z0).natAbs := by simp only [dS, hne, ↓reduceDIte]; exact heq
  rw [this]; exact h z0 hz0

theorem sg_le_natAbs (s : Bool) (w z : ℤ) :
    (((sg s * (w - z) : ℤ)) : ℝ) ≤ (((w - z).natAbs : ℕ) : ℝ) := by
  have : sg s * (w - z) ≤ ((w - z).natAbs : ℤ) := by
    rcases sg_cases s with h | h <;> rw [h] <;> omega
  have h2 : (((sg s * (w - z) : ℤ)) : ℝ) ≤ (((w - z).natAbs : ℤ) : ℝ) := Int.cast_le.mpr this
  simpa using h2

/-- **L4 (assembly)**. -/
theorem distAsm : DistAsmStmt := by
  intro T F γ L e G c cs KA KB tg D' u v' K δ0 hG hD0 hD ha hu0 hu hv0 hv hK0 hK hδ0 hδ side slot
    hsep own hown
  have hKA : 0 ≤ KA := by linarith
  obtain ⟨key, hkey⟩ : ∃ key : Fin c.rows.length → ℤ,
      ∀ v, key v = sg (side v) * endS (c.rows.get v) (side v) := ⟨_, fun _ => rfl⟩
  obtain ⟨grp, hgrp⟩ : ∃ grp : Fin c.rows.length → Fin (2 * D'),
      ∀ v w, grp v = grp w ↔ side v = side w ∧ slot v = slot w := by
    refine ⟨fun v => finProdFinEquiv ((if side v then 1 else 0 : Fin 2), slot v), ?_⟩
    intro v w
    constructor
    · intro h
      have := finProdFinEquiv.injective h
      rw [Prod.mk.injEq] at this
      refine ⟨?_, this.2⟩
      have h1 := this.1
      revert h1
      cases side v <;> cases side w <;> decide
    · rintro ⟨h1, h2⟩
      simp only [h1, h2]
  have hinj : ∀ v w, grp v = grp w → key v = key w → v = w := by
    intro v w hg hk
    obtain ⟨h1, h2⟩ := (hgrp v w).1 hg
    by_contra hne
    have hE : endS (c.rows.get v) (side v) = endS (c.rows.get w) (side w) := by
      rw [hkey, hkey, h1] at hk
      rw [h1]
      rcases sg_cases (side w) with h | h <;> rw [h] at hk <;> omega
    exact hsep v w h1 h2 hne (by rw [hE])
  let H : HallD T F γ c cs KA tg :=
    { D := 2 * D', D_pos := by omega, D_le := hD, side := side, grp := grp,
      pos := Rank.rank grp key
      pos_inj := fun v k hg hp => Rank.rank_inj hinj hg hp
      sep := fun v w hg hne => hsep v w ((hgrp v w).1 hg).1 ((hgrp v w).1 hg).2 hne }
  refine ⟨H, fun v => rfl, fun v => ⟨(hown v).1, (hown v).2.1⟩, ?_⟩
  intro v k hg hpos x hx
  have hg' : grp k = grp v := hg
  have hp' : Rank.rank grp key v < Rank.rank grp key k := hpos
  have hlt : key v < key k := Rank.lt_of_rank_lt hinj hg'.symm hp'
  have hs : side k = side v := ((hgrp k v).1 hg').1
  -- ordering of components inside the group
  have ordf : ∀ w1 w2, grp w1 = grp v → grp w2 = grp v → key w1 < key w2 →
      ∀ p ∈ Reg cs KA tg (endS (c.rows.get w1) (side w1)),
      ∀ q ∈ Reg cs KA tg (endS (c.rows.get w2) (side w2)), sg (side v) * p < sg (side v) * q := by
    intro w1 w2 h1 h2 hl
    have s1 : side w1 = side v := ((hgrp w1 v).1 h1).1
    have s2 : side w2 = side v := ((hgrp w2 v).1 h2).1
    have hne : w1 ≠ w2 := fun h => by subst h; exact lt_irrefl _ hl
    have hsl : slot w1 = slot w2 := ((hgrp w1 v).1 h1).2.trans ((hgrp w2 v).1 h2).2.symm
    have hR := hsep w1 w2 (s1.trans s2.symm) hsl hne
    rw [hkey, hkey, s1, s2] at hl
    have hl' : sg (side v) * endS (c.rows.get w1) (side w1) < sg (side v) * endS (c.rows.get w2) (side w2) := by
      rw [s1, s2]; exact hl
    exact ord_of_key hKA (side v) hl' hR
  -- the intermediate rows
  set M : Finset (Fin c.rows.length) := Finset.univ.filter
    (fun l => grp l = grp v ∧ Rank.rank grp key v < Rank.rank grp key l ∧
      Rank.rank grp key l < Rank.rank grp key k) with hM
  have hmid : midH F γ H own v k = ∑ l ∈ M, ((tagW F γ (own l) : ℕ) : ℝ) := rfl
  have hMc : M.card + 1 = Rank.rank grp key k - Rank.rank grp key v := by
    convert Rank.mid_card hinj hg'.symm hlt
  have hΔ : ((H.pos k - H.pos v : ℕ) : ℝ) = (M.card : ℝ) + 1 := by
    have : H.pos k - H.pos v = M.card + 1 := hMc.symm
    rw [this]; push_cast; ring
  choose I hIU hIc using fun l => (hown l).2.2.2.2
  set σ : ℤ := sg (side v) with hσ
  let J : Fin c.rows.length → Finset ℤ := fun l => (I l).image (fun y => σ * y)
  have hσ0 : σ ≠ 0 := by rcases sg_cases (side v) with h | h <;> rw [hσ, h] <;> norm_num
  have hinjσ : Function.Injective (fun y : ℤ => σ * y) := mul_right_injective₀ hσ0
  have hJc : ∀ l, (J l).card = (I l).card := fun l => Finset.card_image_of_injective _ hinjσ
  have hMmem : ∀ l ∈ M, grp l = grp v ∧ key v < key l ∧ key l < key k := by
    intro l hl
    simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨h0, h1, h2⟩ := hl
    exact ⟨h0, Rank.lt_of_rank_lt hinj h0.symm h1, Rank.lt_of_rank_lt hinj (h0.trans hg'.symm) h2⟩
  have hJd : ∀ l ∈ M, ∀ l' ∈ M, l ≠ l' → Disjoint (J l) (J l') := by
    intro l hl l' hl' hne
    obtain ⟨g1, -, -⟩ := hMmem l hl
    obtain ⟨g2, -, -⟩ := hMmem l' hl'
    have s1 : side l = side v := ((hgrp l v).1 g1).1
    have s2 : side l' = side v := ((hgrp l' v).1 g2).1
    have hsl : slot l = slot l' := ((hgrp l v).1 g1).2.trans ((hgrp l' v).1 g2).2.symm
    have hR := hsep l l' (s1.trans s2.symm) hsl hne
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨a, ha1, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb1, hb⟩ := Finset.mem_image.mp hy'
    have : b = a := hinjσ hb
    subst this
    exact reg_disj hR (hIU l b ha1) (hIU l' b hb1)
  -- the witness data
  have hnb : ∀ z, z ∈ S0 c (c.rows.get v) → ∃ p ∈ Reg cs KA tg (endS (c.rows.get v) (side v)),
      (KA - 216) * (tagW F γ (own v) : ℝ) ≤ sgnB (side v) * ((p - z : ℤ) : ℝ) :=
    fun z hz => (hown v).2.2.1 z hz
  -- the reference site of `x`: its own site, or site `0` for the left boundary bond `(−1, 2)` of a core block
  -- (repair R1: that bond is owned by a core block whose box contains `0`)
  set s0 : ℤ := if x.1 = ((-1 : ℤ), 2) then 0 else x.1.1 with hs0
  have hsite : SiteOf F γ L (own k) s0 := by
    have hx' : InBlk F γ L (own k) x := (Finset.mem_filter.mp hx).2
    cases hok : own k with
    | free s =>
      rw [hok] at hx'; simp only [InBlk] at hx'
      have hE : x.1 ≠ ((-1 : ℤ), 2) := by rw [hx']; simp
      simp [SiteOf, hs0, hx']
    | core b =>
      rw [hok] at hx'
      rcases hx' with hm | ⟨hE, h0⟩
      · have hE : x.1 ≠ ((-1 : ℤ), 2) := by
          intro hE
          have := QPBXTCCls.bbox_nonnegC F γ b.k b.S hm
          rw [hE] at this; norm_num at this
        simpa [SiteOf, hs0, hE] using hm
      · simpa [SiteOf, hs0, hE] using h0
  obtain ⟨q, hqU, hq⟩ := (hown k).2.2.2.1 s0 hsite
  rw [hs] at hq
  have hcore : x.1.2 = 2 → 1 ≤ tagW F γ (own k) := by
    intro h2
    have hx' : InBlk F γ L (own k) x := (Finset.mem_filter.mp hx).2
    cases hok : own k with
    | free s =>
      rw [hok] at hx'; simp only [InBlk] at hx'
      have : x.1.2 = 0 := by rw [hx']
      rw [this] at h2; exact absurd h2 (by decide)
    | core b => exact ha b
  -- S0 nonempty
  have hne0 : (S0 c (c.rows.get v)).Nonempty := by
    obtain ⟨y, hy⟩ : (QPBXTCCert.act (c.rows.get v)).Nonempty := by
      have := (hown v).1
      cases hok : own v with
      | free s => rw [hok] at this; exact ⟨s, this.1⟩
      | core b => rw [hok] at this; obtain ⟨y, hy, -⟩ := this.2.2.1; exact ⟨y, hy⟩
    exact ⟨y, act_sub_S0 c _ hy⟩
  -- the core estimate
  set St : ℝ := ∑ l ∈ M, ((tagW F γ (own l) : ℕ) : ℝ) with hSt
  have hSt0 : 0 ≤ St := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set ε : ℝ := if x.1.2 = 2 then 1 else 0 with hε
  have hεm : ε ≤ (tagW F γ (own k) : ℝ) := by
    rw [hε]; split_ifs with h2
    · exact_mod_cast hcore h2
    · exact Nat.cast_nonneg _
  have hε1 : ε ≤ 1 := by rw [hε]; split_ifs <;> norm_num
  set T : ℝ := u * (tagW F γ (own v) : ℝ) + v' * (tagW F γ (own k) : ℝ) + 2 * K * midH F γ H own v k +
      δ0 * ((H.pos k - H.pos v : ℕ) : ℝ) with hT
  have hz : ∀ z ∈ S0 c (c.rows.get v), T + ε ≤ ((sg (side v) * (s0 - z) : ℤ) : ℝ) := by
    intro z hzS
    obtain ⟨p, hpU, hp⟩ := hnb z hzS
    have hpq : σ * p < σ * q := ordf v k rfl hg' hlt p hpU q hqU
    have hc := count_between M J hJd (σ * p) (σ * q) (by
      intro l hl y hy
      obtain ⟨g1, h1, h2⟩ := hMmem l hl
      obtain ⟨a, ha1, rfl⟩ := Finset.mem_image.mp hy
      have := ordf v l rfl g1 h1 p hpU a (hIU l a ha1)
      have := ordf l k g1 hg' h2 a (hIU l a ha1) q hqU
      exact ⟨by assumption, by assumption⟩)
    have hc' : ((∑ l ∈ M, (I l).card : ℕ) : ℤ) + 1 ≤ σ * q - σ * p := by
      rcases hc with hc | hc
      · simpa [hJc] using hc
      · omega
    have hcard : ((∑ l ∈ M, (2 * tagW F γ (own l) + 1) : ℕ) : ℤ) ≤ ((∑ l ∈ M, (I l).card : ℕ) : ℤ) := by
      exact_mod_cast Finset.sum_le_sum fun l _ => hIc l
    have hcard' : (2 * (St) + M.card : ℝ) + 1 ≤ ((σ * q - σ * p : ℤ) : ℝ) := by
      have h1 : ((∑ l ∈ M, (2 * tagW F γ (own l) + 1) : ℕ) : ℝ) = 2 * St + M.card := by
        rw [hSt]; push_cast; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      have h2 : ((∑ l ∈ M, (2 * tagW F γ (own l) + 1) : ℕ) : ℝ) + 1 ≤ ((σ * q - σ * p : ℤ) : ℝ) := by
        exact_mod_cast (by omega : ((∑ l ∈ M, (2 * tagW F γ (own l) + 1) : ℕ) : ℤ) + 1 ≤ σ * q - σ * p)
      linarith
    have hσR : sgnB (side v) = (σ : ℝ) := by rw [sgnB_eq]
    rw [hσR] at hp
    rw [hσR] at hq
    have hmv : (0 : ℝ) ≤ tagW F γ (own v) := Nat.cast_nonneg _
    have hmk : (0 : ℝ) ≤ tagW F γ (own k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hu hmv
    have e2 := mul_le_mul_of_nonneg_right hv hmk
    have e3 : K * St ≤ St := by
      have := mul_le_mul_of_nonneg_right hK hSt0; linarith
    have e4 : δ0 * ((M.card : ℝ) + 1) ≤ (M.card : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ (M.card : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) M.card; linarith
      have := mul_le_mul_of_nonneg_right hδ h0; linarith
    rw [hΔ, hmid] at hT
    have hcast : ((sg (side v) * (s0 - z) : ℤ) : ℝ) = (σ : ℝ) * (s0 : ℝ) - σ * z := by
      rw [← hσ]; push_cast; ring
    rw [hcast]
    push_cast at hp hq hcard'
    linarith
  -- conclude
  have hε0 : 0 ≤ ε := by rw [hε]; split_ifs <;> norm_num
  have hsgR : (-1 : ℝ) ≤ ((sg (side v) : ℤ) : ℝ) ∧ ((sg (side v) : ℤ) : ℝ) ≤ 1 := by
    rcases sg_cases (side v) with h | h <;> rw [h] <;> norm_num
  -- the margin at the coordinate's site(s): at the edge bond (`x.1.1 = −1`, reference site `0`, `ε = 1`) the
  -- site `−1` loses at most `|σ| = 1` of the margin `T + 1` at site `0`
  have hzT : ∀ z ∈ S0 c (c.rows.get v), T ≤ ((sg (side v) * (x.1.1 - z) : ℤ) : ℝ) ∧
      (x.1.2 = 2 → T ≤ ((sg (side v) * (x.1.1 + 1 - z) : ℤ) : ℝ)) := by
    intro z hzS
    have h1 := hz z hzS
    by_cases hE : x.1 = ((-1 : ℤ), 2)
    · have hs : s0 = 0 := by simp [hs0, hE]
      have hx1 : x.1.1 = -1 := by rw [hE]
      have hx2 : x.1.2 = 2 := by rw [hE]
      have hε' : ε = 1 := by rw [hε]; simp [hx2]
      rw [hs] at h1
      rw [hx1]
      push_cast at h1 ⊢
      refine ⟨by linarith [hsgR.2], fun _ => by linarith⟩
    · have hs : s0 = x.1.1 := by simp [hs0, hE]
      rw [hs] at h1
      push_cast at h1 ⊢
      refine ⟨by linarith, fun h2 => ?_⟩
      have hε' : ε = 1 := by rw [hε]; simp [h2]
      linarith [hsgR.1]
  rw [hG]
  unfold distK
  split_ifs with h2
  · rw [Nat.cast_min]
    refine le_min (le_dS_real hne0 _ _ fun z hzS => ?_) (le_dS_real hne0 _ _ fun z hzS => ?_)
    · exact (hzT z hzS).1.trans (sg_le_natAbs (side v) x.1.1 z)
    · exact ((hzT z hzS).2 h2).trans (sg_le_natAbs (side v) (x.1.1 + 1) z)
  · exact le_dS_real hne0 _ _ fun z hzS => (hzT z hzS).1.trans (sg_le_natAbs (side v) x.1.1 z)

end QRYCDist
