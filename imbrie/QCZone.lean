import imbrie.QCRouteC
import imbrie.QUGCeZone
import imbrie.PPDefs
import imbrie.PPA2
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt

/-! # QCZone · the site zone of a row and the ring births (task T5)

`Q = resBox e = [lo e + 1, hi e]`; a birth of history clock `j` with guard `S` is read at PX clock `j + 1`,
its box is `S` padded by `padK (j + 1)` and cut to the chain (`I1WRun.boxS`); it is tested when the box lies
in `Q`, ring otherwise (`QUGCbStmt.Tested`, `Ring`).

**The zone.** `Zone e L r`: the integers `z` whose point box of radius `r` (cut to the chain) lies in `Q`.
`Ω_j = Zone e L (padK (j + 1))`.
* `padK_succ`: `padK (k+1) = padK k + (K_cmp + C_inv) a_{k+1} + 3 a_k` (the recession of the zone per clock);
* `boxIn_iff`, `tested_boxIn`, `ring_not_boxIn`: tested/ring in inequality form (`BoxIn`);
* `tested_sub_zone`: the guard of a tested birth of clock `j` lies in `Ω_j`;
* `ctx_sub_zone`: the context `ctxG` of a principal of the row lies in `Zone (padK k)` for every PX clock
  `k < X.k` (so in `Ω_j` for every `j < jOf`); `zone_excludes_ctx_end`: it does NOT lie in the zone of the
  row's own clock (the end of the context is at distance `h + 1 < padK X.k` from the end of `Q`);
* **(i)** `ring_far`: every site of a ring guard `S` of radius `r` is farther than `r' − r − (|S| − 1)` from
  every point of `Zone r'`;
* **(ii)+(iii)** `iv_misses_zone`: an interval that shares a site with a ring guard of radius `r`, with
  `(|I| − 1) + (|S| − 1) ≤ r' − r`, has no point in `Zone r'`; `iv_sub_zone` (the reach clause): an interval
  with a point in `Zone r'` and `|I| − 1 ≤ r' − r` lies in `Zone r`.

**The zone-relative `RingZoneSep`.** `RingZoneSepZ Z b ringG Ω`: a pending record of grade `< b` whose extent
meets a ring guard has no site in `Ω`. `ringZoneSepZ_of_len`: it holds for `Ω = Zone r'` when every such
extent lies in an interval of at most `ℓ` sites, every ring guard has at most `g` sites and is ring at a
radius `≤ r`, and `ℓ + g + r ≤ r'`. `RingZoneSepZ.misses_tested`: then the extent is disjoint from every
guard whose box of radius `r'` lies in `Q`.

**The numbers at T\*.** `corg_parT_le` (`C_org ≤ 398`), `margin_T` (`ℓ + g ≤ 12355 a_{j+2} + 3 a_{j+1}` for
`ℓ ≤ C_org a_{j+1}`, `g ≤ G a_{k+1}`, `k ≤ j`), `clock_margin_T` (the per-clock inequality of the
agreement zones with up to `29` widths per pass), `sigma_T` (`σ_k ≥ 12142 a_{k+2}`).

**(R2) without the depth condition.** `ring_guard_misses_chg`: at a point of `Dr''`, a ring guard that lies
in one cell of the row's partition contains no changed site (`QUGCeZone.ringCell_far`).
`noRingOverCore_of_site`: `QCRouteC.NoRingOverCore` from one site of the core's block that no ring guard
contains (nesting of guards: `I1Geom.guards_nested`, `QCShal.older_guard_misses_core`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QCZone
open PP

/-! ## 1. The collar of a birth box -/

/-- The collar of the box of a birth at PX clock `k`. -/
def padK (bp : BoxPar) (P : PX.Params) (k : ℕ) : ℕ :=
  bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3)

/-- **The recession of the zone per clock.** -/
theorem padK_succ (bp : BoxPar) (P : PX.Params) {k : ℕ} (h0 : bp.k0 ≤ k) :
    padK bp P (k + 1) = padK bp P k + ((bp.Kcmp + bp.Cinv) * P.a (k + 1) + 3 * P.a k) := by
  have hs : reach bp P (k + 1) = reach bp P k + (bp.Cinv + bp.Kcmp + 3) * P.a k := by
    unfold reach
    rw [Finset.sum_Ico_succ_top (by omega)]
  unfold padK
  rw [hs]
  ring

theorem padK_mono (bp : BoxPar) (P : PX.Params) {k k' : ℕ} (h0 : bp.k0 ≤ k) (hk : k ≤ k') :
    padK bp P k ≤ padK bp P k' := by
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [padK_succ bp P (h0.trans hm)]
    omega

/-! ## 2. The zone -/

/-- **The zone of radius `r`**: the integers whose point box of radius `r`, cut to the chain, lies in `Q`. -/
def Zone (e : CD.Key) (L r : ℕ) : Set ℤ :=
  {z | CD.lo e + 1 ≤ max (z - (r : ℤ)) 0 ∧ min (z + (r : ℤ)) ((L : ℤ) - 1) ≤ CD.hi e}

/-- The box of `S` of radius `r`, cut to the chain, lies in `Q` (inequality form). -/
def BoxIn (e : CD.Key) (L : ℕ) (S : Iv) (r : ℕ) : Prop :=
  CD.lo e + 1 ≤ max (S.lo - (r : ℤ)) 0 ∧ min (S.hi + (r : ℤ)) ((L : ℤ) - 1) ≤ CD.hi e

theorem mem_zone {e : CD.Key} {L r : ℕ} {z : ℤ} :
    z ∈ Zone e L r ↔ CD.lo e + 1 ≤ max (z - (r : ℤ)) 0 ∧ min (z + (r : ℤ)) ((L : ℤ) - 1) ≤ CD.hi e :=
  Iff.rfl

theorem boxIn_iff {e : CD.Key} {L : ℕ} {S : Iv} {r : ℕ} (hL : 0 < L) (hS1 : S.lo ≤ (L : ℤ) - 1)
    (hS2 : 0 ≤ S.hi) :
    (boxOf 0 L S r).sites ⊆ QPT1Def.resBox e ↔ BoxIn e L S r := by
  have hS0 := S.le
  constructor
  · intro h
    have h1 : max (S.lo - (r : ℤ)) 0 ∈ (boxOf 0 L S r).sites := by
      rw [QPDRO1.mem_boxOf hL (by omega) (by omega)]
      omega
    have h2 : min (S.hi + (r : ℤ)) ((L : ℤ) - 1) ∈ (boxOf 0 L S r).sites := by
      rw [QPDRO1.mem_boxOf hL (by omega) (by omega)]
      omega
    have h1' := h h1
    have h2' := h h2
    simp only [QPT1Def.resBox, Finset.mem_Icc] at h1' h2'
    exact ⟨h1'.1, h2'.2⟩
  · rintro ⟨h1, h2⟩ y hy
    rw [QPDRO1.mem_boxOf hL (by omega) (by omega)] at hy
    simp only [QPT1Def.resBox, Finset.mem_Icc]
    omega

/-- **A guard whose box lies in `Q` lies in the zone of the box's radius.** -/
theorem tested_sub_zone {e : CD.Key} {L : ℕ} {S : Iv} {r : ℕ} (h : BoxIn e L S r) {z : ℤ}
    (hz1 : S.lo ≤ z) (hz2 : z ≤ S.hi) : z ∈ Zone e L r := by
  unfold BoxIn at h
  rw [mem_zone]
  omega

/-- **(i) A ring guard is far from the later zones**: every site `y` of a guard `S` whose box of radius `r`
is not in `Q` is farther than `r' − r − (S.hi − S.lo)` from every point of `Zone r'`. -/
theorem ring_far {e : CD.Key} {L : ℕ} {S : Iv} {r r' : ℕ} (hR : ¬ BoxIn e L S r) {z : ℤ}
    (hz : z ∈ Zone e L r') {y : ℤ} (hy1 : S.lo ≤ y) (hy2 : y ≤ S.hi) :
    (r' : ℤ) - r - (S.hi - S.lo) < |y - z| := by
  have ha1 := le_abs_self (y - z)
  have ha2 := neg_le_abs (y - z)
  rw [mem_zone] at hz
  unfold BoxIn at hR
  rcases not_and_or.1 hR with h | h <;> omega

/-- **(ii)+(iii) An interval that shares a site with a ring guard misses the later zones.** -/
theorem iv_misses_zone {e : CD.Key} {L : ℕ} {S : Iv} {r r' : ℕ} (hR : ¬ BoxIn e L S r) {I : Iv}
    (hm : I.Meets S) (hlen : (I.hi - I.lo) + (S.hi - S.lo) ≤ (r' : ℤ) - r) {w : ℤ}
    (hw1 : I.lo ≤ w) (hw2 : w ≤ I.hi) : w ∉ Zone e L r' := by
  intro hw
  obtain ⟨hm1, hm2⟩ := hm
  have hI := I.le
  have hS := S.le
  have hc1 : S.lo ≤ max I.lo S.lo := le_max_right _ _
  have hc2 : max I.lo S.lo ≤ S.hi := by omega
  have hfar := ring_far hR hw hc1 hc2
  have habs : |max I.lo S.lo - w| ≤ I.hi - I.lo := by
    rw [abs_le]
    constructor <;> omega
  omega

/-- **The reach clause**: an interval with a point in `Zone r'` and at most `r' − r + 1` sites lies in
`Zone r`. -/
theorem iv_sub_zone {e : CD.Key} {L r r' : ℕ} {I : Iv} {z : ℤ} (hz : z ∈ Zone e L r')
    (hz1 : I.lo ≤ z) (hz2 : z ≤ I.hi) (hlen : I.hi - I.lo ≤ (r' : ℤ) - r) {w : ℤ}
    (hw1 : I.lo ≤ w) (hw2 : w ≤ I.hi) : w ∈ Zone e L r := by
  rw [mem_zone] at hz ⊢
  omega

theorem len_eq (I : Iv) : (I.len : ℤ) = I.hi - I.lo + 1 := by
  have := I.le
  unfold Iv.len
  omega

/-- **The context of a principal of the row lies in the zone of every earlier clock.** -/
theorem ctx_sub_zone (bp : BoxPar) (P : PX.Params) {L : ℕ} (R : PP.Reg) (X : State L) (i : X.ord.idx)
    {e : CD.Key} (hlo : (boxG bp P 0 R X i).lo = CD.lo e + 1)
    (hhi : (boxG bp P 0 R X i).hi = CD.hi e) {k : ℕ} (hk : k < X.k) (h0 : bp.k0 ≤ k)
    (ha : 1 ≤ P.a k) {z : ℤ} (hz1 : (ctxG P R X i).lo ≤ z) (hz2 : z ≤ (ctxG P R X i).hi) :
    z ∈ Zone e L (padK bp P k) := by
  have hp : padK bp P k ≤ reach bp P X.k := QPDRO1.pad_le_reach bp P hk h0 ha
  have hGlo := QUGCbStmt.boxOf_lo L (ctxG P R X i) (reach bp P X.k + 1)
  have hGhi := QUGCbStmt.le_boxOf_hi L (ctxG P R X i) (reach bp P X.k + 1)
  have hlo' : (boxOf 0 L (ctxG P R X i) (reach bp P X.k + 1)).lo = CD.lo e + 1 := hlo
  have hhi' : (boxOf 0 L (ctxG P R X i) (reach bp P X.k + 1)).hi = CD.hi e := hhi
  rw [hlo'] at hGlo
  rw [hhi'] at hGhi
  rw [mem_zone]
  push_cast at hGlo hGhi
  omega

/-- **The zone of the row's own clock does not contain the end of the context**: a point at distance `h + 1`
from an uncut end of `Q` is in no zone of radius `> h + 1`. -/
theorem zone_excludes_ctx_end {e : CD.Key} {L r h : ℕ} {z : ℤ} (hend : z + ((h : ℤ) + 1) = CD.hi e)
    (hcut : CD.hi e < (L : ℤ) - 1) (hr : h + 1 < r) : z ∉ Zone e L r := by
  intro hz
  rw [mem_zone] at hz
  omega

/-! ## 3. Tested and ring births of a row -/

section Row
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt

variable {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- A tested birth has `BoxIn` at the radius of its clock. -/
theorem tested_boxIn {r : RowKey} {x : coords e → ℝ} {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hT : Tested F γ L e r x j q) (hL : 0 < L) (hS1 : q.2.2.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ q.2.2.hi) :
    BoxIn e L q.2.2 (padK F.bp (F.Pr γ (ofBox e x)) (j + 1)) :=
  (boxIn_iff hL hS1 hS2).1 hT.2.2

/-- A ring birth fails `BoxIn` at the radius of its clock. -/
theorem ring_not_boxIn {r : RowKey} {x : coords e → ℝ} {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hR : Ring F γ L e r x j q) (hL : 0 < L) (hS1 : q.2.2.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ q.2.2.hi) :
    ¬ BoxIn e L q.2.2 (padK F.bp (F.Pr γ (ofBox e x)) (j + 1)) :=
  fun h => hR.2.2 ((boxIn_iff hL hS1 hS2).2 h)

end Row

/-! ## 4. The zone-relative `RingZoneSep` -/

section Sep
variable {L : ℕ}

/-- **`RingZoneSep` relative to a zone `Ω`**: a pending record of grade `< b` whose extent meets a ring guard
has no site in `Ω`. -/
def RingZoneSepZ (Z : GState L) (b : ℕ) (ringG : List Iv) (Ω : Set ℤ) : Prop :=
  ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < b →
    (∃ S ∈ ringG, ¬ Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) (clip L S)) →
    ∀ y ∈ Z.st.part.phys (Z.st.pend.entry q).base, ((y : ℕ) : ℤ) ∉ Ω

/-- **The zone-relative `RingZoneSep` from the lengths and the margin.** -/
theorem ringZoneSepZ_of_len (Z : GState L) (b : ℕ) (ringG : List Iv) (e : CD.Key) (r r' ℓ g : ℕ)
    (hext : ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < b →
      ∃ I : Iv, Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L I ∧ I.len ≤ ℓ)
    (hring : ∀ S ∈ ringG, (∃ r₀, r₀ ≤ r ∧ ¬ BoxIn e L S r₀) ∧ S.len ≤ g)
    (hmargin : ℓ + g + r ≤ r') :
    RingZoneSepZ Z b ringG (Zone e L r') := by
  intro q hq hex y hy
  obtain ⟨S, hS, hnd⟩ := hex
  obtain ⟨I, hI, hIlen⟩ := hext q hq
  obtain ⟨⟨r₀, hr₀, hR⟩, hSlen⟩ := hring S hS
  obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 hnd
  have hwI := mem_clip.1 (hI hw1)
  have hwS := mem_clip.1 hw2
  have hyI := mem_clip.1 (hI hy)
  have hm : I.Meets S := ⟨by omega, by omega⟩
  have e1 := len_eq I
  have e2 := len_eq S
  exact iv_misses_zone hR hm (by omega) hyI.1 hyI.2

/-- Under the zone-relative `RingZoneSep`, the extent is disjoint from every guard whose box of the zone's
radius lies in `Q` (every tested guard of that radius). -/
theorem RingZoneSepZ.misses_tested {Z : GState L} {b : ℕ} {ringG : List Iv} {e : CD.Key} {r' : ℕ}
    (h : RingZoneSepZ Z b ringG (Zone e L r')) {T : Iv} (hT : BoxIn e L T r')
    (q : Z.st.pend.idx) (hq : (Z.st.pend.entry q).grade < b)
    (hex : ∃ S ∈ ringG, ¬ Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) (clip L S)) :
    Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) (clip L T) := by
  rw [Finset.disjoint_left]
  intro y hy hyT
  have hyT' := mem_clip.1 hyT
  exact h q hq hex y hy (tested_sub_zone hT hyT'.1 hyT'.2)

end Sep

/-! ## 5. The numbers at T* -/

/-- `C_org ≤ 398` at T*. -/
theorem corg_parT_le : QPConstEx.parT.Corg ≤ 398 := by
  unfold PP.RegParams.Corg
  norm_num [QPConstEx.parT, PP.sCells]

/-- **(ii)+(iii) at T\***: a hull of at most `C_org a_{j+1}` sites and a guard of at most `G a_{k+1}` sites,
`k ≤ j`, fit in one recession `12355 a_{j+2} + 3 a_{j+1}` of the zone. -/
theorem margin_T {j k : ℕ} (hk : k ≤ j) {ℓ g : ℕ}
    (hℓ : (ℓ : ℝ) ≤ QPConstEx.parT.Corg * QPConstEx.aT (j + 1))
    (hg : (g : ℝ) ≤ QPConstEx.parT.G * QPConstEx.aT (k + 1)) :
    ℓ + g ≤ 12355 * QPConstEx.aT (j + 2) + 3 * QPConstEx.aT (j + 1) := by
  have hC := corg_parT_le
  have ha0 : (0 : ℝ) ≤ QPConstEx.aT (j + 1) := Nat.cast_nonneg _
  have h1 : (ℓ : ℝ) ≤ 398 * QPConstEx.aT (j + 1) :=
    hℓ.trans (mul_le_mul_of_nonneg_right hC ha0)
  have hmono : QPConstEx.aT (k + 1) ≤ QPConstEx.aT (j + 1) :=
    QPConstEx.aT_strictMono.monotone (by omega)
  have h2 : (g : ℝ) ≤ 216 * QPConstEx.aT (j + 1) := by
    have hG : QPConstEx.parT.G = 216 := rfl
    rw [hG] at hg
    have : (QPConstEx.aT (k + 1) : ℝ) ≤ QPConstEx.aT (j + 1) := by exact_mod_cast hmono
    linarith
  have h3 : QPConstEx.aT (j + 1) ≤ QPConstEx.aT (j + 2) := (QPConstEx.aT_lt_succ (j + 1)).le
  have h1' : ℓ ≤ 398 * QPConstEx.aT (j + 1) := by exact_mod_cast h1
  have h2' : g ≤ 216 * QPConstEx.aT (j + 1) := by exact_mod_cast h2
  omega

/-- **The per-clock inequality of the agreement zones at T\***: `c ≤ 29` widths of the next pass, one
low hull and one ring guard fit in one recession of the zone. -/
theorem clock_margin_T (j : ℕ) {c : ℕ} (hc : c ≤ 29) :
    c * (398 * QPConstEx.aT (j + 2)) + 398 * QPConstEx.aT (j + 1) + 216 * QPConstEx.aT (j + 1) ≤
      12355 * QPConstEx.aT (j + 2) + 3 * QPConstEx.aT (j + 1) := by
  have h3 : QPConstEx.aT (j + 1) ≤ QPConstEx.aT (j + 2) := (QPConstEx.aT_lt_succ (j + 1)).le
  have h4 : c * (398 * QPConstEx.aT (j + 2)) ≤ 29 * (398 * QPConstEx.aT (j + 2)) :=
    Nat.mul_le_mul_right _ hc
  omega

/-- **(i) at T\***: `σ_k = 12355 a_{k+2} + 3 a_{k+1} − 216 a_{k+1} ≥ 12142 a_{k+2}`. -/
theorem sigma_T (k : ℕ) :
    12142 * QPConstEx.aT (k + 2) + 216 * QPConstEx.aT (k + 1) ≤
      12355 * QPConstEx.aT (k + 2) + 3 * QPConstEx.aT (k + 1) := by
  have h3 : QPConstEx.aT (k + 1) ≤ QPConstEx.aT (k + 2) := (QPConstEx.aT_lt_succ (k + 1)).le
  omega

/-! ## 6. (R2) without the depth condition -/

section R2
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeZone

/-- **A ring guard that lies in one cell of the row's partition contains no changed site.** -/
theorem ring_guard_misses_chg {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r)
    (hP : PCoh (runL F par' γ L e r.1 x (jOf F.par e)).Y.st (runL F par' γ L e r.1 x (jOf F.par e)).F)
    (hd : (runL F par' γ L e r.1 x (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hB : ∀ i, (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.IsBooking
      ((runL F par' γ L e r.1 x (jOf F.par e)).Y.st.ord.entry i).book)
    (hcut : ∀ j q, Ring F γ L e r.1 x j q →
      ∃ f, clip L q.2.2 ⊆ (partF F par' γ L e r.1 x).cell f)
    {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (hR : Ring F γ L e r.1 x j q)
    (y : Fin L) (hy : y ∈ chg (L := L) r.1) : y ∉ clip L q.2.2 := by
  intro hyq
  have hmem := ring_mem_ringCells (par' := par') hR y hyq
  have hfar := ringCell_far hc hne hx hP hd hB hcut y hy _ hmem
  rw [Nat.dist_self] at hfar
  have ha := hc.2 (ofBox e x) (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.k
  omega

/-- **(R2) without the depth condition**: if some site of the core's block lies in no ring guard, no ring
core current at clock `k` has its guard over the core's block. -/
theorem noRingOverCore_of_site {par : RegParams} {H : List I1Geom.BirthRec} (hH : I1Geom.Adm par H)
    (k : ℕ) {P : Core} (hP : P ∈ (I1Geom.fReg par H k).cores) (ring : Core → Prop)
    (hne : ∀ Q, ring Q → P ≠ Q) {L : ℕ} {y : Fin L} (hy : y ∈ clip L P.iv)
    (hmiss : ∀ Q ∈ (I1Geom.fReg par H k).cores, ring Q → y ∉ clip L Q.guard) :
    QCRouteC.NoRingOverCore par H k P ring := by
  intro Q hQ hr hmeet
  by_cases hle : Q.tag ≤ P.tag
  · exact QCShal.older_guard_misses_core hH k hP hQ (hne Q hr) hle hmeet
  · have hPg : P.iv.Sub P.guard := ((I1Geom.fwf hH k).k3 P hP).1
    rcases I1Geom.guards_nested hH k P hP Q hQ (hne Q hr) (not_le.1 hle).le with h1 | ⟨_, h2, _⟩
    · exact h1 (I1Geom.meets_of_sub_of_meets hPg hmeet)
    · exact hmiss Q hQ hr (clip_mono (PP.A2.sub_trans hPg h2) hy)

end R2

end QCZone
