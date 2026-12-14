import imbrie.QAPairGeoFee

/-! # Every coordinate of the radius stencil is close to the booking anchor -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP

namespace QAShell
variable {L j : ℕ} {R : PP.Reg} {Y : GState L} {C : ℝ} {Q : Finset ℤ}
  {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "φ₀" => (QAPair.dist C (L := L) (Q := Q))

theorem stencil {n d : ℕ} {s : Fin L} {J : PP.Iv} {z : ℤ}
    (hs : J.lo ≤ (s.val:ℤ) ∧ (s.val:ℤ) ≤ J.hi)
    (hl : J.len ≤ 210 * n) (hd : d ≤ 42371 * n)
    (hz : (boxOf 0 L J d).lo - 1 ≤ z ∧ z ≤ (boxOf 0 L J d).hi) :
    |(((s.val : ℤ) - z : ℤ) : ℝ)| ≤ 43000 * (n:ℝ) := by
  rw [QPKeys.boxOf_lo,QPKeys.boxOf_hi] at hz
  unfold PP.Iv.len at hl
  have ha : |(s.val : ℤ) - z| ≤ 43000 * (n:ℤ) := by
    rw [abs_le]
    constructor <;> omega
  exact_mod_cast ha

theorem pad_window (j : ℕ) :
    reach (F₀).bp ((F₀).P γ) (j+1) + 1 ≤ 42371 * QPConstEx.aT (j+1) := by
  refine le_trans ?_ (QRYC.pad_le_F3g (Crec := Crec) (P := P) (q := QUConst.qStar) (γ := γ) j)
  unfold QPGeoFz.padK
  omega

theorem stencil_dist (hw : PP.WFReg QPConstEx.parT j R) (hc : PCoh Y.st R) (hk : Y.st.k = j+1)
    (hC : 100000 ≤ C) (i : Y.st.ord.idx) (hb : Y.st.part.IsBooking (Y.st.ord.entry i).book)
    (hs : (Y.st.ord.entry i).anchor ∈ Y.st.part.phys (Y.st.ord.entry i).book)
    (hn : QPConstEx.aT (j+1) ≤ (Y.st.ord.entry i).grade)
    (hb' : (Y.st.ord.entry i).book.card ≤ 3 * (Y.st.ord.entry i).grade)
    (c : QPT2Cat.crd Q) :
    let I := RT.boxP (F₀).bp ((F₀).P γ) 0 L Y.st.part (Y.st.ord.entry i).book Y.st.k
    I.lo - 1 ≤ c.1.1 ∧ c.1.1 ≤ I.hi →
      φ₀ c (Y.st.ord.entry i).anchor ≤ 11/25 * (Y.st.ord.entry i).grade := by
  dsimp only
  rw [RT.boxP_eq_boxG hw.cells_disjoint hc i]
  intro hz
  let J := ctxG ((F₀).P γ) R Y.st i
  let n := (Y.st.ord.entry i).grade
  have hl : J.len ≤ 210 * n := by
    have h := QPCBox.ctx_len_le ((F₀).P γ) QPConstEx.parT j hw hc i hb
    change (J.len:ℝ) ≤ 4/3 * (((Y.st.ord.entry i).book.card:ℝ) + 24 * (QPConstEx.aT Y.st.k:ℝ) +
      216 * (QPConstEx.aT (j+1):ℝ) / (17/10)) at h
    rw [hk] at h
    have ha : (QPConstEx.aT (j+1):ℝ) ≤ n := by exact_mod_cast hn
    have hb0 : ((Y.st.ord.entry i).book.card:ℝ) ≤ 3 * (n:ℝ) := by exact_mod_cast hb'
    have ht : (J.len:ℝ) ≤ 210 * (n:ℝ) := by linarith only [h,hb0,ha,Nat.cast_nonneg n (α := ℝ)]
    exact_mod_cast ht
  have hd : reach (F₀).bp ((F₀).P γ) Y.st.k + 1 ≤ 42371 * n := by
    rw [hk]
    exact (pad_window j).trans (Nat.mul_le_mul_left _ hn)
  have he := stencil (QUGCbBase.phys_sub_ctxG ((F₀).P γ) R i hs) hl hd hz
  have hD : 0 < C := by linarith
  apply (div_le_iff₀ hD).2
  have hmul : 11/25 * (n : ℝ) * 100000 ≤ 11/25 * (n : ℝ) * C :=
    mul_le_mul_of_nonneg_left hC (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
  linarith

end QAShell
