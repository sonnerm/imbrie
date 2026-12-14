import imbrie.QULaRepair
import imbrie.QULaWit
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QRColEdge · collar-birth gap ("mechanism C"): what the local samples do at the collar edges

Log: `QR_COL_log.md`. Truth check of `QRD7.CollarOpIn` / `QRD3.ClsCollar` / the plain `opIn` of
`QRD4.DanFieldsC` at the births whose box leaves `Q`.

The three runs the plain clause is asked on use samples that are FIXED outside a box:
* the local completed run at `y ∈ Dr''`: `ofBox e y` (`QPRLT1.ofBox`);
* the local formal run at the witness sample: `QPLR.wL e ω = ofBox e (sample …)`;
* the class pass states of D3: `QPT2Cat.ext (QuC …) ω`.
Outside its box each of these has field `0`, transverse field `1`, bond `0` (`ofBox_out`, `ext_out`). In
particular the bond `bond (lo e − 1)` coupling `lo e − 1` to the collar site `lo e` is `0`
(`ofBox_bond_left`, `wL_bond_left`), while the bond `bond (hi e)` coupling `hi e` to `hi e + 1` is a box
coordinate (no lemma: it is not fixed).

**QULa's collar atom.** At QULa's row shape (soft collar `μ (lo e) = false`, clock-0 birth `β` with
`B.lo = lo e + 1`), the booking `buf {lo e}` of the local collar atom leaves `clip S` at the single site
`lo e − 1` (`qula_book_sub`; `QULa.witness_guard_lo_eq` gives `S.lo = lo e`). At that site the local
sample is a free spin with no bond to the box (`qula_offsite_free`). So the plain clause at this atom
holds iff its operator (the second-order self-bracket of the hard collar site) does not act on `lo e − 1`,
which on paper it does not (its value is a function of the local energy differences at `lo e`, which read
`Z_{lo e − 1}` only through `bond (lo e − 1) = 0`). That last step reads values of the prefix and is not
formalised here; see the log for the verdict.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCol

open MBL ImbrieModel PX PX.PW PX.RS PX.SB QPRun QPT1Price QPRLT1
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. The samples outside their box -/

/-- **The local sample outside the box**: field `0`, transverse field `1`, bond `0`. -/
theorem ofBox_out (e : CD.Key) (x : coords e → ℝ) {z : ℤ} (hz : z ∉ CD.box e) :
    field (ofBox e x) z = 0 ∧ transverse (ofBox e x) z = 1 ∧ bond (ofBox e x) z = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ofBox, QPT2Cat.ofSample, field, transverse, bond, hz]

/-- `lo e − 1` is not a site of the box. -/
theorem lo_sub_one_not_mem (e : CD.Key) : CD.lo e - 1 ∉ CD.box e := by
  simp [CD.box]

/-- `lo e − 2` is not a site of the box. -/
theorem lo_sub_two_not_mem (e : CD.Key) : CD.lo e - 2 ∉ CD.box e := by
  simp [CD.box]

/-- **The left collar edge is decoupled in every local sample**: `bond (lo e − 1) = 0`. -/
theorem ofBox_bond_left (e : CD.Key) (x : coords e → ℝ) : bond (ofBox e x) (CD.lo e - 1) = 0 :=
  (ofBox_out e x (lo_sub_one_not_mem e)).2.2

/-- **The left collar edge is decoupled in the witness's local sample** `QPLR.wL e ω`. -/
theorem wL_bond_left (e : CD.Key) (ω : Disorder) : bond (QPLR.wL e ω) (CD.lo e - 1) = 0 :=
  ofBox_bond_left e _

/-- **The class sample outside its box** (`QPT2Cat.ext T ω`, used by D3's class runs at `T = QuC …`):
field `0`, transverse field `1`, bond `0`. -/
theorem ext_out (T : Finset ℤ) (ω : Disorder) {z : ℤ} (hz : z ∉ T) :
    field (QPT2Cat.ext T ω) z = 0 ∧ transverse (QPT2Cat.ext T ω) z = 1 ∧ bond (QPT2Cat.ext T ω) z = 0 := by
  rw [QPT2Cat.ext_apply]
  exact ⟨by simp [field, hz], by simp [transverse, hz], by simp [bond, hz]⟩

/-- **The site `lo e − 1` is a free spin of the local sample**: no field, transverse field `1`, and no bond
to either neighbour. -/
theorem ofBox_left_free (e : CD.Key) (x : coords e → ℝ) :
    field (ofBox e x) (CD.lo e - 1) = 0 ∧ transverse (ofBox e x) (CD.lo e - 1) = 1 ∧
      bond (ofBox e x) (CD.lo e - 2) = 0 ∧ bond (ofBox e x) (CD.lo e - 1) = 0 :=
  ⟨(ofBox_out e x (lo_sub_one_not_mem e)).1, (ofBox_out e x (lo_sub_one_not_mem e)).2.1,
    (ofBox_out e x (lo_sub_two_not_mem e)).2.2, ofBox_bond_left e x⟩

/-! ## 2. QULa's collar atom: its booking leaves the guard only at `lo e − 1` -/

section QULaShape
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **At QULa's shape the booking `buf {lo e}` of the local collar atom lies in `clip S ∪ {lo e − 1}`**:
the witness's guard of `β` starts exactly at `lo e` (`QULa.witness_guard_lo_eq`) and contains
`B ∋ lo e + 1`. -/
theorem qula_book_sub (hW : RowWit F par' γ L e r ω H μ j) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H)
    (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1) (hc : 1 ≤ (QULa.colSite e h1 hL).val) :
    (buf (Ival.point ((QULa.colSite e h1 hL).val : ℤ)) : Finset (Fin L)) ⊆
      insert (QULa.predSite (QULa.colSite e h1 hL) hc) (clip L β.S) := by
  have hv := QULa.colSite_val e h1 hL
  have hle := β.B.le
  have hBS := (hW.2.1.recs β hβ).BS
  have hS := QULa.witness_guard_lo_eq hW.2.1 (x := QULa.colSite e h1 hL) (by omega)
    (by rw [hv, zero_add]; exact hsoft) hβ hk (by rw [hv]; exact hB)
  obtain ⟨-, h2⟩ := hBS
  intro y hy
  rw [buf, Finset.mem_filter] at hy
  have hy2 := hy.2
  unfold Prefix.InBuffer at hy2
  rw [QULa.point_lo, QULa.point_hi] at hy2
  by_cases hyp : (y.val : ℤ) = ((QULa.colSite e h1 hL).val : ℤ) - 1
  · refine Finset.mem_insert.2 (Or.inl ?_)
    apply Fin.ext
    have := QULa.predSite_val (QULa.colSite e h1 hL) hc
    omega
  · refine Finset.mem_insert.2 (Or.inr ?_)
    rw [mem_clip]
    omega

/-- **The off-guard site of QULa's collar atom is a free spin of every local sample**: the only site of the
booking outside `clip S` is `lo e − 1`, where `ofBox e x` has no field and no bond to the box. -/
theorem qula_offsite_free (hW : RowWit F par' γ L e r ω H μ j) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hsoft : μ (CD.lo e) = false) {β : I1Geom.BirthRec} (hβ : β ∈ H)
    (hk : β.k = 0) (hB : β.B.lo = CD.lo e + 1) (hc : 1 ≤ (QULa.colSite e h1 hL).val)
    (x : coords e → ℝ) :
    (buf (Ival.point ((QULa.colSite e h1 hL).val : ℤ)) : Finset (Fin L)) ⊆
        insert (QULa.predSite (QULa.colSite e h1 hL) hc) (clip L β.S) ∧
      ((QULa.predSite (QULa.colSite e h1 hL) hc).val : ℤ) = CD.lo e - 1 ∧
      field (ofBox e x) (CD.lo e - 1) = 0 ∧ bond (ofBox e x) (CD.lo e - 2) = 0 ∧
      bond (ofBox e x) (CD.lo e - 1) = 0 := by
  have hv := QULa.colSite_val e h1 hL
  have hp := QULa.predSite_val (QULa.colSite e h1 hL) hc
  obtain ⟨f0, -, b2, b1⟩ := ofBox_left_free e x
  exact ⟨qula_book_sub hW h1 hL hsoft hβ hk hB hc, by omega, f0, b2, b1⟩

end QULaShape

/-! ## 3. Non-vacuity: QULa's concrete witness has the shape -/

/-- QULa's concrete witness (`QULa.rowWit_W`, every `P, q, par', γ`, `L = 647`, `e = (40, 5, 6)`) has
the shape of §2; its collar atom's booking `{4, 5, 6}` lies in `clip S ∪ {4}`, and site `4` is free in every
local sample. -/
theorem qula_offsite_free_W (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (x : coords QULa.eW → ℝ) :
    ∃ (h1 : 1 ≤ CD.lo QULa.eW) (hL : CD.lo QULa.eW + 1 < (QULa.LW : ℤ))
      (hc : 1 ≤ (QULa.colSite (L := QULa.LW) QULa.eW h1 hL).val),
      (buf (Ival.point ((QULa.colSite (L := QULa.LW) QULa.eW h1 hL).val : ℤ)) : Finset (Fin QULa.LW)) ⊆
        insert (QULa.predSite (QULa.colSite QULa.eW h1 hL) hc) (clip QULa.LW (QULa.βW P q par' γ).S) ∧
      bond (ofBox QULa.eW x) (CD.lo QULa.eW - 1) = 0 := by
  have h1 : 1 ≤ CD.lo QULa.eW := by show (1 : ℤ) ≤ 5; norm_num
  have hL : CD.lo QULa.eW + 1 < (QULa.LW : ℤ) := by show (5 : ℤ) + 1 < 647; norm_num
  have hc : 1 ≤ (QULa.colSite (L := QULa.LW) QULa.eW h1 hL).val := by
    have := QULa.colSite_val (L := QULa.LW) QULa.eW h1 hL
    have h5 : CD.lo QULa.eW = 5 := rfl
    omega
  refine ⟨h1, hL, hc, ?_, ofBox_bond_left _ x⟩
  exact qula_book_sub (QULa.rowWit_W P q par' γ) h1 hL (QULa.μW_five P q γ)
    (List.mem_singleton_self _) rfl (by show (6 : ℤ) = 5 + 1; norm_num) hc

end QRCol
