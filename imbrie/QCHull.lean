import imbrie.QCZone
import imbrie.PPDefs
import imbrie.PPA3
import imbrie.I1WRun

/-! # QCHull · the hull of a pending record, the box and the zone (task T6(b))

**The hull bound** for a state `Y` with a register `R` (`hull_pend`): if `R` is well formed before `Strong_k`
(`PP.WFReg par k R`), the partition of `Y` is coherent with `R` (`RS.PCoh`), every pending base is a booking,
and (P3) and `RegBound` hold, then the extent of every pending record `q` lies in a union of stored cells `I`
with `|I| ≤ (4/3)(10 s p_q + G a_{k+1}/q₋)`. It is `QPCI.Iso.extent_len` without the canonical run: the proof
uses nothing else (`PP.A3_U`, `RS.rsI_qcount_le`). For `s = 3` and `p_q < b`: `|I| ≤ 40 b + (4/3) G a_{k+1}/q₋`
(`hull_low`); at T\* with `b = a_{k+2}`: `≤ 246 a_{k+1}` (`hull_len_T`).

**What the completed run along an admissible history has** (`hext_wRunC`): `GF.runM_wRunC` gives the clock,
the formal register, `PCoh` and the roster ((J2) pending bookings, (P2), (P3)) of the state after the completed
pass; `I1Geom.wfReg` gives `WFReg` of the formal register. The ONE input that is not on the tree for the
completed run is `RegBound` (the cells meeting an origin interval number at most `10 s n_o`); it is the
hypothesis `hreg`. `regBound_cpassC`: it passes through the completed pass as soon as the base of every
selected record has at most `10 s p` cells.

**Hull bound + margin.**
* `LowPendIn Z b T K`: every nonzero pending record of grade `< b` whose extent meets the guard `T` has its
  extent, its origin interval and its anchor in `K`. `lowPendIn_of_hull`: it holds when the hulls have at most
  `ℓ` sites, (P2) holds, and `K` contains every site within `ℓ − 1` of `T`.
* `ringZoneSepZ_wRunC`, `lowPendIn_wRunC`: the two consumers at the pass state of the completed run.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QCHull
open PP

variable {L : ℕ}

/-! ## 1. The hull bound -/

/-- The cells of a pending base number at most `10 s p` ((P3) and `RegBound`). -/
theorem base_card_le {P : Params} {Y : GState L} (h3 : P3 P Y) (hreg : RegBound P Y)
    (q : Y.st.pend.idx) :
    (Y.st.pend.entry q).base.card ≤ 10 * P.s * (Y.st.pend.entry q).grade := by
  have hreach := h3.reach q
  have hr : (Y.st.part.meeting (Y.ori q).I).card ≤ 10 * P.s * (Y.ori q).n := hreg (Y.orig q)
  have hno := h3.grade q
  have h1 := Finset.card_le_card_sdiff_add_card (s := (Y.st.pend.entry q).base)
    (t := Y.st.part.meeting (Y.ori q).I)
  have h6 : P.s * (Y.ori q).n ≤ P.s * (Y.st.pend.entry q).grade := Nat.mul_le_mul_left _ hno
  have h7 : 10 * P.s * (Y.ori q).n = 10 * (P.s * (Y.ori q).n) := by ring
  have h8 : 10 * P.s * (Y.st.pend.entry q).grade = 10 * (P.s * (Y.st.pend.entry q).grade) := by ring
  rw [h7] at hr
  rw [h8]
  omega

/-- **The hull of a booking**: a union of stored cells that contains it, of length
`≤ (4/3)(|Σ| + G a_{k+1}/q₋)`. -/
theorem hull_booking {par : RegParams} {k : ℕ} {R : Reg} {X : State L} (hWF : WFReg par k R)
    (hPC : PCoh X R) {B : Finset (Fin X.part.n)} (hB : X.part.IsBooking B) :
    ∃ I : Iv, UnionOfCells R.cells I ∧ X.part.phys B ⊆ clip L I ∧
      (I.len : ℝ) ≤ 4 / 3 * ((B.card : ℝ) + par.G * par.a (k + 1) / par.qm) := by
  have hd := hWF.cells_disjoint
  have hU := unionOfCells_snap R.cells hd (ivOf (X.part.phys B))
  refine ⟨snap R.cells (ivOf (X.part.phys B)), hU.1,
    (rsI_sub_clip_ivOf _).trans (clip_mono hU.2), ?_⟩
  have hq : qcount R.cells (snap R.cells (ivOf (X.part.phys B))) ≤ B.card :=
    rsI_qcount_le hPC hd hB
  have hA3 := A3_U par k R hWF _ hU.1
  have hq' : (qcount R.cells (snap R.cells (ivOf (X.part.phys B))) : ℝ) ≤ B.card := by
    exact_mod_cast hq
  linarith

/-- **The hull of a pending record.** -/
theorem hull_pend {par : RegParams} {k : ℕ} {R : Reg} {P : Params} {Y : GState L}
    (hWF : WFReg par k R) (hPC : PCoh Y.st R)
    (hbk : ∀ q, Y.st.part.IsBooking (Y.st.pend.entry q).base) (h3 : P3 P Y) (hreg : RegBound P Y)
    (q : Y.st.pend.idx) :
    ∃ I : Iv, UnionOfCells R.cells I ∧ Y.st.part.phys (Y.st.pend.entry q).base ⊆ clip L I ∧
      (I.len : ℝ) ≤ 4 / 3 * (10 * P.s * ((Y.st.pend.entry q).grade : ℝ) +
        par.G * par.a (k + 1) / par.qm) := by
  obtain ⟨I, hU, hsub, hlen⟩ := hull_booking hWF hPC (hbk q)
  refine ⟨I, hU, hsub, hlen.trans ?_⟩
  have hc := base_card_le h3 hreg q
  have hc' : ((Y.st.pend.entry q).base.card : ℝ) ≤ 10 * P.s * ((Y.st.pend.entry q).grade : ℝ) := by
    exact_mod_cast hc
  linarith

/-- **The hull of a low pending record** (`s = 3`, grade `< b`): at most `40 b + (4/3) G a_{k+1}/q₋` sites;
in the form `QCZone.ringZoneSepZ_of_len` and `lowPendIn_of_hull` consume. -/
theorem hull_low {par : RegParams} {k : ℕ} {R : Reg} {P : Params} {Y : GState L}
    (hWF : WFReg par k R) (hPC : PCoh Y.st R)
    (hbk : ∀ q, Y.st.part.IsBooking (Y.st.pend.entry q).base) (h3 : P3 P Y) (hreg : RegBound P Y)
    (hs : P.s = 3) {b ℓ : ℕ}
    (hℓ : 40 * (b : ℝ) + 4 / 3 * (par.G * par.a (k + 1) / par.qm) ≤ ℓ) :
    ∀ q : Y.st.pend.idx, (Y.st.pend.entry q).grade < b →
      ∃ I : Iv, Y.st.part.phys (Y.st.pend.entry q).base ⊆ clip L I ∧ I.len ≤ ℓ := by
  intro q hq
  obtain ⟨I, -, hsub, hlen⟩ := hull_pend hWF hPC hbk h3 hreg q
  refine ⟨I, hsub, ?_⟩
  have hq' : ((Y.st.pend.entry q).grade : ℝ) ≤ b := by exact_mod_cast hq.le
  have hs' : (P.s : ℝ) = 3 := by exact_mod_cast hs
  rw [hs'] at hlen
  have h : (I.len : ℝ) ≤ ℓ := by linarith
  exact_mod_cast h

/-- **The number at T\***: with `b = a_{k+2}` the hull of a low pending record has at most `246 a_{k+1}`
sites (`40 · 1.9 + (4/3) · 216 / 1.7 = 245.41…`). -/
theorem hull_len_T (k : ℕ) :
    40 * ((QPConstEx.aT (k + 2) : ℕ) : ℝ) +
        4 / 3 * (QPConstEx.parT.G * QPConstEx.parT.a (k + 1) / QPConstEx.parT.qm) ≤
      ((246 * QPConstEx.aT (k + 1) : ℕ) : ℝ) := by
  have h := (QPConstEx.aT_ratio (k + 1)).2
  have hG : QPConstEx.parT.G = 216 := rfl
  have hq : QPConstEx.parT.qm = 17 / 10 := rfl
  have ha : QPConstEx.parT.a (k + 1) = QPConstEx.aT (k + 1) := rfl
  rw [hG, hq, ha]
  push_cast
  have h0 : (0 : ℝ) ≤ QPConstEx.aT (k + 1) := Nat.cast_nonneg _
  have e : (4 : ℝ) / 3 * (216 * (QPConstEx.aT (k + 1) : ℝ) / (17 / 10)) =
      8640 / 51 * (QPConstEx.aT (k + 1) : ℝ) := by ring
  rw [e]
  linarith

/-! ## 2. `RegBound` through the completed pass -/

/-- **`RegBound` passes through the completed pass** as soon as the base of every selected record has at
most `10 s p` cells (the new origins are the bases of the selected records). -/
theorem regBound_cpassC (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (hr : RegBound P Y)
    (hbase : ∀ i ∈ Weak.sel P Y.st, (Weak.base Y.st i).card ≤ 10 * P.s * (Y.st.ord.entry i).grade) :
    RegBound P (PX.FC.cpassC P Y π lng) := by
  rintro (o' | i)
  · exact hr o'
  · show (Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st i.1))).card ≤
      10 * P.s * (Y.st.ord.entry i.1).grade
    rw [PX.PW.meeting_phys]
    exact hbase i.1 i.2

/-! ## 3. Hull bound + margin: the box -/

/-- **`LowPendIn`**: every nonzero pending record of grade `< b` whose extent meets the guard `T` has its
extent, its origin interval and its anchor in `K`. -/
def LowPendIn (Z : GState L) (b : ℕ) (T : Iv) (K : Finset (Fin L)) : Prop :=
  ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < b → (Z.st.pend.entry q).op ≠ 0 →
    ¬ Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) (clip L T) →
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ K ∧ (Z.ori q).I ⊆ K ∧
      (Z.st.pend.entry q).anchor ∈ K

/-- **Hull bound + margin → `LowPendIn`**: `K` contains every site within `ℓ − 1` of the guard. -/
theorem lowPendIn_of_hull (Z : GState L) (b : ℕ) (T : Iv) (K : Finset (Fin L)) (ℓ : ℕ)
    (hext : ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < b →
      ∃ I : Iv, Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L I ∧ I.len ≤ ℓ)
    (h2 : P2 Z)
    (hK : ∀ y : Fin L, T.lo - (ℓ : ℤ) < ((y : ℕ) : ℤ) → ((y : ℕ) : ℤ) < T.hi + (ℓ : ℤ) → y ∈ K) :
    LowPendIn Z b T K := by
  intro q hq _ hnd
  obtain ⟨I, hI, hIlen⟩ := hext q hq
  obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 hnd
  have hwI := mem_clip.1 (hI hw1)
  have hwT := mem_clip.1 hw2
  have e1 := QCZone.len_eq I
  have hsub : Z.st.part.phys (Z.st.pend.entry q).base ⊆ K := by
    intro y hy
    have hyI := mem_clip.1 (hI hy)
    exact hK y (by omega) (by omega)
  exact ⟨hsub, (h2.sub q).trans hsub, hsub (h2.sub q (h2.anchor q))⟩

/-! ## 4. The completed run along an admissible history -/

section Run
open I1WRun PX.FC PX.GF

variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The hull of the low pending records of the pass state of the completed run** along an admissible
history: everything is on the tree except `RegBound` of that state (`hreg`). -/
theorem hext_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0)
    (hs3 : W.P.s = 3) (j : ℕ)
    (hreg : RegBound W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))) {b ℓ : ℕ}
    (hℓ : 40 * (b : ℝ) + 4 / 3 * (W.par.G * W.par.a (j + 1) / W.par.qm) ≤ ℓ) :
    ∀ q : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.idx,
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).grade < b →
      ∃ I : Iv, (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
          ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base ⊆ clip L I ∧
        I.len ≤ ℓ := by
  have hM := runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
  have hWF : WFReg W.par j (wRunC par W D ω o Y0 F0 H j).F := by
    rw [hM.F]
    exact I1Geom.wfReg hH j
  have hPC : PCoh (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
      (wRunC par W D ω o Y0 F0 H j).F := ⟨hM.pcoh.stored, hM.pcoh.free⟩
  exact hull_low hWF hPC hM.rosterZ.st.pendBk hM.rosterZ.p3 hreg hs3 hℓ

/-- **The zone-relative `RingZoneSep` at the pass state of the completed run** (the hypothesis `hext` of
`QCZone.ringZoneSepZ_of_len` discharged up to `RegBound`). -/
theorem ringZoneSepZ_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0)
    (hs3 : W.P.s = 3) (j : ℕ)
    (hreg : RegBound W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))) {b ℓ : ℕ}
    (hℓ : 40 * (b : ℝ) + 4 / 3 * (W.par.G * W.par.a (j + 1) / W.par.qm) ≤ ℓ)
    (ringG : List Iv) (e : CD.Key) (r r' g : ℕ)
    (hring : ∀ S ∈ ringG, (∃ r₀, r₀ ≤ r ∧ ¬ QCZone.BoxIn e L S r₀) ∧ S.len ≤ g)
    (hmargin : ℓ + g + r ≤ r') :
    QCZone.RingZoneSepZ (wPassC par W (wRunC par W D ω o Y0 F0 H j)) b ringG
      (QCZone.Zone e L r') :=
  QCZone.ringZoneSepZ_of_len _ b ringG e r r' ℓ g (hext_wRunC hP hH hs hs3 j hreg hℓ) hring hmargin

/-- **`LowPendIn` at the pass state of the completed run** from the margin of the box. -/
theorem lowPendIn_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0)
    (hs3 : W.P.s = 3) (j : ℕ)
    (hreg : RegBound W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))) {b ℓ : ℕ}
    (hℓ : 40 * (b : ℝ) + 4 / 3 * (W.par.G * W.par.a (j + 1) / W.par.qm) ≤ ℓ)
    (T : Iv) (K : Finset (Fin L))
    (hK : ∀ y : Fin L, T.lo - (ℓ : ℤ) < ((y : ℕ) : ℤ) → ((y : ℕ) : ℤ) < T.hi + (ℓ : ℤ) → y ∈ K) :
    LowPendIn (wPassC par W (wRunC par W D ω o Y0 F0 H j)) b T K :=
  lowPendIn_of_hull _ b T K ℓ (hext_wRunC hP hH hs hs3 j hreg hℓ)
    (runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j).rosterZ.p2 hK

end Run

end QCHull
