import imbrie.QULiFam
import imbrie.QPRun
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QPConstExRule
import imbrie.QPConstExFam

/-! # QULiWin · the window clause of RLV between the two formal runs of a Type I row (worker QULi)

Round of 2026-12-07 20:00, item 3, row `QULi`. Log: `QU_LI_log.md`.

The only input of RLV that neither the clocks `w`, `l` nor the start values give is the window clause
`ValSt.rq` between the two formal runs (`QULi.RqT1`). The two runs use the parameters `F.Pr γ ω` and
`F.Pr γ (wL e ω)` (`RT.withRq`): the window factor of a record is the coordinate radius, at the run's OWN
sample, of its window box `RT.boxP` (the `12 a_k`-cell collar of its booking padded by `reach_k + 1`).

* §1 `rq_Pr`; `rad_wL`: on a box inside `resBox e` the local sample has the witness's radius;
  `WinBoxAt`/`WinBoxT1` (same window box on both sides, inside `resBox e`) and `rqT1_of_winBox`: the window
  clause reduced to a statement on boxes (no value, no sample).
* §2 the mechanism that makes `WinBoxT1` fail at QULd's families: the window box of a record reaches
  `12 a_k + reach_k + 1` sites to the left of its booking (`boxP_lo_le`), and at `F3`, for every clock
  `k ≥ 1`, QULd's value box `KmT … k` starts closer than that to `∂Q` (`dKm_le_win_F3`,
  `edge_mem_KmT`, `winBox_leaves_F3`): a record booked at the inner edge of `Km k` has its window box
  outside `resBox e`, where the local sample is the fixed block `(0, 1, 0)`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QULi

open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRLT1

variable {L : ℕ}

/-! ## 1. The window clause as a box condition -/

/-- **The window factor of a record at a row's parameters** is the coordinate radius, at the sample, of
its window box `RT.boxP` (computed from the base parameters `F.P γ`, the partition, the booking, the
clock). -/
theorem rq_Pr (F : RuleFam) (γ : ℝ) (ω : Disorder) (Y : GState L) (i : Y.st.ord.idx) :
    (F.Pr γ ω).rq L Y.st.part (Y.st.ord.entry i).book Y.st.k =
      rad ω (RT.boxP F.bp (F.P γ) 0 L Y.st.part (Y.st.ord.entry i).book Y.st.k) := rfl

/-- **On a box inside `resBox e`** (its sites and the bonds `J_{lo−1}, …, J_{hi}` inside `CD.box e`) the local
sample `wL e ω` has the radius of `ω`. -/
theorem rad_wL {e : CD.Key} (ω : Disorder) {B : Birth.Geometry.Ival} (h1 : CD.lo e + 1 ≤ B.lo)
    (h2 : B.hi ≤ CD.hi e) : rad (QPLR.wL e ω) B = rad ω B := by
  have hb := blockEq_ofBox e ω
  have hag : Birth.Records.AgreeOn B ω (QPLR.wL e ω) := by
    refine ⟨fun x hx => ?_, fun k hk1 hk2 => ?_⟩
    · have hm : x ∈ CD.box e := by
        simp only [CD.box, Finset.mem_Icc]
        exact ⟨by have := hx.1; omega, by have := hx.2; omega⟩
      exact ⟨(hb x hm).1, (hb x hm).2.1⟩
    · have hm : k ∈ CD.box e := by
        simp only [CD.box, Finset.mem_Icc]
        constructor <;> omega
      exact (hb k hm).2.2
  exact (Prefix.Inventory.radius_agrees B hag).symm

/-- **The window boxes of one clock**: for every correspondence on `K`, every record of `Y` booked
inside `Km` has the same window box as its partner in `Y'`, and that box lies in `resBox e`. A statement
on partitions, bookings and clocks only. -/
def WinBoxAt (F : RuleFam) (γ : ℝ) (e : CD.Key) (Km K : Finset (Fin L)) (Y Y' : GState L) : Prop :=
  ∀ (ei : I1RLDefs.LocIso K Y Y') (g : I1RLDefs.OSub K Y), Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ Km →
    RT.boxP F.bp (F.P γ) 0 L Y'.st.part (Y'.st.ord.entry (ei.eo g).1).book Y'.st.k =
        RT.boxP F.bp (F.P γ) 0 L Y.st.part (Y.st.ord.entry g.1).book Y.st.k ∧
      CD.lo e + 1 ≤ (RT.boxP F.bp (F.P γ) 0 L Y.st.part (Y.st.ord.entry g.1).book Y.st.k).lo ∧
      (RT.boxP F.bp (F.P γ) 0 L Y.st.part (Y.st.ord.entry g.1).book Y.st.k).hi ≤ CD.hi e

/-- **The window clause from the window boxes.** -/
theorem rqAt_of_winBox {F : RuleFam} {γ : ℝ} {e : CD.Key} (ω : Disorder) {Km K : Finset (Fin L)}
    {Y Y' : GState L} (h : WinBoxAt F γ e Km K Y Y') :
    RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) Km K Y Y' := by
  intro ei g hg
  obtain ⟨hb, h1, h2⟩ := h ei g hg
  rw [rq_Pr, rq_Pr, hb]
  exact rad_wL ω h1 h2

/-- **The window boxes at every clock `< j + 1` of every row witness on positive volume.** -/
def WinBoxT1 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    WinBoxAt F γ e (Km L e j k) (K L e j k)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)

/-- **`RqT1` from the window boxes.** -/
theorem rqT1_of_winBox {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : WinBoxT1 F par' γ K Km) :
    RqT1 F par' γ K Km :=
  fun L e r ω H μ j hW hL0 k hk => rqAt_of_winBox ω (h L e r ω H μ j hW hL0 k hk)

/-! ## 2. Why `WinBoxT1` fails at QULd's families -/

/-- **The window box reaches `12 a_k + reach_k + 1` sites to the left of every booked site** (cut at the
left end of `Λ`), whatever the cells: the quotient collar is at least `12 a_k` sites wide
(`QULd.preimage_lo_le_sub`). -/
theorem boxP_lo_le (bp : BoxPar) (P : Params) (part : PX.Partition L) (book : Finset (Fin part.n))
    (k : ℕ) {y : Fin L} (hy : y ∈ part.phys book) :
    (RT.boxP bp P 0 L part book k).lo ≤
      max ((y : ℤ) - ((12 * P.a k : ℕ) : ℤ) - ((reach bp P k + 1 : ℕ) : ℤ)) 0 := by
  have e : RT.boxP bp P 0 L part book k = boxOf 0 L (RT.ctxP P part book k) (reach bp P k + 1) := rfl
  have e2 : RT.ctxP P part book k = PP.preimage (RT.pcells part) (ivOf (part.phys book)) (12 * P.a k) :=
    rfl
  rw [e, QPKeys.boxOf_lo, e2]
  have h1 := QULd.preimage_lo_le_sub (RT.pcells part) (ivOf (part.phys book)) (12 * P.a k)
  have h2 := (QPKeys.ivOf_mem hy).1
  apply max_le_max _ le_rfl
  omega

section F3
open QPConstEx

/-- **At `F3`, for every clock `k ≥ 1`, QULd's value box `Km k` is shallower than the window reach**
`12 a_{k+1} + reach_{k+1}` of a record of history clock `k` (PX clock `k + 1`): `c_p ≤ 4000`, `r0 ≤ 481`.
(The same inequality is QULd's `hN_F3`, which `PrinRest` needs.) -/
theorem dKm_le_win_F3 (ρ0 : ℝ≥0) (ε : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) {k : ℕ}
    (hk : 1 ≤ k) :
    QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) k ≤
      12 * (PT ε).a (k + 1) + reach (bpT ρ0) (PT ε) (k + 1) := by
  rw [QULd.dKm_F3, QULd.reach_bpT]
  have h40 := aT_ge k
  have hS := QULd.aT_le_sum hk
  have hr := (aT_ratio_nat k).2
  have hm1 : (cp + 432) * ∑ i ∈ Finset.range k, aT (i + 1) ≤
      4432 * ∑ i ∈ Finset.range k, aT (i + 1) := Nat.mul_le_mul_right _ (by omega)
  have hm2 : cp * aT (k + 1) ≤ 4000 * aT (k + 1) := Nat.mul_le_mul_right _ hcp
  show _ ≤ 12 * aT (k + 1) + _
  generalize (cp + 432) * ∑ i ∈ Finset.range k, aT (i + 1) = X at hm1 ⊢
  generalize cp * aT (k + 1) = Y at hm2 ⊢
  generalize ∑ i ∈ Finset.range k, aT (i + 1) = S at hm1 hS ⊢
  omega

/-- **The inner edge of `Km k`**: the site at distance `dKm k + 1` from `lo e` lies in QULd's `KmT … k`
when `Q` is wide enough on the right. -/
theorem edge_mem_KmT {r0 : ℕ} {p g : ℕ → ℕ} {e : CD.Key} {j k : ℕ} {y : Fin L}
    (hy : (y : ℤ) = CD.lo e + 1 + QULd.dKm r0 p g k)
    (hwide : (y : ℤ) + QULd.dKm r0 p g k ≤ CD.hi e) : y ∈ QULd.KmT r0 p g L e j k := by
  show y ∈ QULd.inner L (QPT1Def.resBox e) (QULd.dKm r0 p g k)
  rw [QULd.mem_inner]
  intro z h1 h2
  simp only [QPT1Def.resBox, Finset.mem_Icc]
  constructor <;> omega

/-- **At `F3`, clock `k ≥ 1`, QULd's families: the window box of a record booked at the inner edge of
`Km k` leaves `resBox e`.** For a key with `0 ≤ lo e` and every state at PX clock `k + 1`, a record whose
booking contains a site `y ≤ lo e + 1 + dKm k` (e.g. the inner edge of `Km k`, `edge_mem_KmT`) has its
window box starting at or before `lo e`: the clause `CD.lo e + 1 ≤ box.lo` of `WinBoxAt` fails, and the
box reads the coordinates left of `CD.box e`, where `wL e ω` is the fixed block `(0, 1, 0)`. -/
theorem winBox_leaves_F3 (ρ0 : ℝ≥0) (ε : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) {k : ℕ}
    (hk : 1 ≤ k) {e : CD.Key} (he : 0 ≤ CD.lo e) (part : PX.Partition L) (book : Finset (Fin part.n))
    {y : Fin L} (hy : y ∈ part.phys book)
    (hye : (y : ℤ) ≤ CD.lo e + 1 + QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) k) :
    ¬ CD.lo e + 1 ≤ (RT.boxP (bpT ρ0) (PT ε) 0 L part book (k + 1)).lo := by
  intro hlo
  have h1 := boxP_lo_le (bpT ρ0) (PT ε) part book (k + 1) hy
  have h2 := dKm_le_win_F3 ρ0 ε hcp hr0 hk
  have h3 : ((y : ℤ) - ((12 * (PT ε).a (k + 1) : ℕ) : ℤ) -
      ((reach (bpT ρ0) (PT ε) (k + 1) + 1 : ℕ) : ℤ)) ≤ CD.lo e := by
    push_cast
    have h2' : (QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) k : ℤ) ≤
        12 * ((PT ε).a (k + 1) : ℤ) + (reach (bpT ρ0) (PT ε) (k + 1) : ℤ) := by exact_mod_cast h2
    omega
  have h4 := max_le h3 he
  omega

end F3

end QULi
