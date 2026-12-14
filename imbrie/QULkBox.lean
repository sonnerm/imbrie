import imbrie.QULdT1
import imbrie.QULfRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULkBox · the Type I box families with a gate margin: `K ⊇ Kg ⊇ Km` (worker QULk)

Round of 2026-12-07 20:00, item 3. Log `QU_LK_log.md` (read its first section: the families of
`QULdT1` are replaced by these).

QULf (`QU_LF_log.md` F2, `QULfAsm.cclockC_runT`) proves the completed side of `QPLR.CClock` at every
clock of the witness's run from a THIRD family `Kg` with `Km ⊆ Kg ⊆ K`, decreasing, carrying the gate
margin `QULfGate.GateMarginF` (the `boxRad k + g_k` neighbourhood of `Kg (k+1)` lies in `Q`), and the
reach `AllClos (Km k) (Kg k)`. QULd's families (`QULdT1.KT`, `KmT`) cannot carry it: their depth grows
like `(c_p + 432) Σ a`, the gate depth like the reach `12358 Σ a` (`gate_forces_depth`, `inner_not_sub`;
numbers in `QULkF3`). Here:

* §1 the depths: `dK 0 = r0`, `dKg k = max (dK k) (gd k)`, `dKm k = dKg k + p k`,
  `dK (k+1) = dKm k + 2 g k` (`gd` the gate depth);
* §2 the families `KT`, `KgT`, `KmT` (Λ-relative inner boxes of `Q = resBox e`, `QULd.inner`): nesting,
  `Kg` decreasing, the guard margin (`QUGSep.Margin`, exact), the pass margin (RLV's `hbox`, every site
  within `p k` of `Km k` lies in `K k`), the reach margin (every site within `p k` of `Km k` lies in
  `Kg k`), **`gateMargin`** (`GateMarginF` on `KgT`), `KmT ⊆ clip (Qiv e)`;
* §3 a gate margin forces depth (`gate_forces_depth`) and an inner box is not inside a deeper one
  (`inner_not_sub`): with them, `QULkF3.no_gate_family_QULd`;
* §4 `GateRest` at `KmT` (`gateRest_ofK`, QULd's argument);
* §5 `PrinRest` at `KT` WITHOUT QULd's `hN` (the principal's booking is never inside `Kg j`, hence
  never inside `Km j`): the near atoms of both principals lie in `K j` by a DIAMETER bound of the atoms
  of both runs at the principal's clock (`PrinRestK`, **`prinRest_ofK`**); the anchor from the state's
  `Book` (`QULfRun.stInv_runT`), the supports from `QUDRSupp.supp_rowWit`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULk

open ImbrieModel PX PX.RS PX.RP QPRun QPT1Def QPT1Price QPRLT1

/-! ## 1. The depth schedule -/

/-- **The depth of `K k`**: `r0` at clock `0`; then the depth of `Kg k` (the larger of the depth of
`K k` and the gate depth `gd k`), plus the pass increment `p k` and twice the guard bound `g k`. -/
def dK (r0 : ℕ) (p g gd : ℕ → ℕ) : ℕ → ℕ
  | 0 => r0
  | k + 1 => max (dK r0 p g gd k) (gd k) + p k + 2 * g k

/-- **The depth of `Kg k`**, the family that carries the gate margin. -/
def dKg (r0 : ℕ) (p g gd : ℕ → ℕ) (k : ℕ) : ℕ := max (dK r0 p g gd k) (gd k)

/-- **The depth of `Km k`.** -/
def dKm (r0 : ℕ) (p g gd : ℕ → ℕ) (k : ℕ) : ℕ := dKg r0 p g gd k + p k

section Depth
variable (r0 : ℕ) (p g gd : ℕ → ℕ)

theorem dK_succ (k : ℕ) : dK r0 p g gd (k + 1) = dKm r0 p g gd k + 2 * g k := rfl

theorem dK_le_dKg (k : ℕ) : dK r0 p g gd k ≤ dKg r0 p g gd k := le_max_left _ _

theorem gd_le_dKg (k : ℕ) : gd k ≤ dKg r0 p g gd k := le_max_right _ _

theorem dKg_le_dKm (k : ℕ) : dKg r0 p g gd k ≤ dKm r0 p g gd k := Nat.le_add_right _ _

theorem dKm_le_dK_succ (k : ℕ) : dKm r0 p g gd k ≤ dK r0 p g gd (k + 1) := by
  rw [dK_succ]
  exact Nat.le_add_right _ _

theorem dK_le_dKm (k : ℕ) : dK r0 p g gd k ≤ dKm r0 p g gd k :=
  (dK_le_dKg r0 p g gd k).trans (dKg_le_dKm r0 p g gd k)

theorem dKg_le_succ (k : ℕ) : dKg r0 p g gd k ≤ dKg r0 p g gd (k + 1) :=
  (dKg_le_dKm r0 p g gd k).trans ((dKm_le_dK_succ r0 p g gd k).trans (dK_le_dKg r0 p g gd (k + 1)))

end Depth

/-! ## 2. The families -/

/-- **The Type I family `K`** (it does not depend on the witness clock `j`). -/
def KT (r0 : ℕ) (p g gd : ℕ → ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  fun L e _ k => QULd.inner L (resBox e) (dK r0 p g gd k)

/-- **The intermediate family `Kg`** (QULf's third family, carrying the gate margin). -/
def KgT (r0 : ℕ) (p g gd : ℕ → ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  fun L e _ k => QULd.inner L (resBox e) (dKg r0 p g gd k)

/-- **The Type I family `Km`.** -/
def KmT (r0 : ℕ) (p g gd : ℕ → ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  fun L e _ k => QULd.inner L (resBox e) (dKm r0 p g gd k)

section Fam
variable (r0 : ℕ) (p g gd : ℕ → ℕ) (L : ℕ) (e : CD.Key) (j : ℕ)

theorem KmT_sub_KgT (k : ℕ) : KmT r0 p g gd L e j k ⊆ KgT r0 p g gd L e j k :=
  QULd.inner_anti (dKg_le_dKm r0 p g gd k)

theorem KgT_sub_KT (k : ℕ) : KgT r0 p g gd L e j k ⊆ KT r0 p g gd L e j k :=
  QULd.inner_anti (dK_le_dKg r0 p g gd k)

theorem KmT_sub_KT (k : ℕ) : KmT r0 p g gd L e j k ⊆ KT r0 p g gd L e j k :=
  (KmT_sub_KgT r0 p g gd L e j k).trans (KgT_sub_KT r0 p g gd L e j k)

theorem KT_succ_sub_KmT (k : ℕ) : KT r0 p g gd L e j (k + 1) ⊆ KmT r0 p g gd L e j k :=
  QULd.inner_anti (dKm_le_dK_succ r0 p g gd k)

theorem KgT_succ_sub (k : ℕ) : KgT r0 p g gd L e j (k + 1) ⊆ KgT r0 p g gd L e j k :=
  QULd.inner_anti (dKg_le_succ r0 p g gd k)

/-- **The guard margin** (`QUGSep.Margin (K (k+1)) (Km k) (g k)`, the field `margin` of the `T1Runs*`
structures at `g = QUGSep.gk F.par`), exact. -/
theorem margin (k : ℕ) :
    QUGSep.Margin (KT r0 p g gd L e j (k + 1)) (KmT r0 p g gd L e j k) (g k) := by
  show QUGSep.Margin (QULd.inner L (resBox e) (dK r0 p g gd (k + 1)))
    (QULd.inner L (resBox e) (dKm r0 p g gd k)) (g k)
  rw [dK_succ]
  exact QULd.margin_inner _ _ _

/-- **The pass margin** (RLV's `hbox` with `s.c * s.a k ≤ p k`): every site of `Λ` within `p k` of
`Km k` lies in `K k`. -/
theorem pass (k : ℕ) :
    ∀ x ∈ KmT r0 p g gd L e j k, ∀ y : Fin L, y.val ≤ x.val + p k → x.val ≤ y.val + p k →
      y ∈ KT r0 p g gd L e j k :=
  fun x hx y h1 h2 => QULd.inner_anti (dK_le_dKg r0 p g gd k)
    (QULd.pass_inner (resBox e) (dKg r0 p g gd k) (p k) x hx y h1 h2)

/-- **The reach margin**: every site of `Λ` within `p k` of `Km k` lies in `Kg k`. -/
theorem reachMargin (k : ℕ) :
    ∀ x ∈ KmT r0 p g gd L e j k, ∀ y : Fin L, y.val ≤ x.val + p k → x.val ≤ y.val + p k →
      y ∈ KgT r0 p g gd L e j k :=
  QULd.pass_inner (resBox e) (dKg r0 p g gd k) (p k)

/-- `Km k` lies in `clip L (Qiv e)` (RLV's `hKQ`). -/
theorem KmT_sub_clip (k : ℕ) : KmT r0 p g gd L e j k ⊆ RS.clip L (Qiv e) :=
  QULd.inner_sub_clip (fun z hz => by
    simp only [resBox, Finset.mem_Icc] at hz
    simp only [Qiv]
    omega) _

theorem KT_mem {k : ℕ} {x : Fin L} (h : x ∈ KT r0 p g gd L e j k) : (x.val : ℤ) ∈ resBox e :=
  QULd.inner_mem h

/-- **The gate margin on `Kg`** (`QULfGate.GateMarginF`), when the gate depth dominates the box radius
plus the guard bound of the previous clock. -/
theorem gateMargin {F : RuleFam} {γ : ℝ}
    (hgd : ∀ k, QULfGate.boxRad F γ k + QUGSep.gk F.par k ≤ gd (k + 1)) :
    QULfGate.GateMarginF F γ L e (KgT r0 p g gd L e j) := by
  intro k x hx y hy0 hy1 hyx
  have hd : QULfGate.boxRad F γ k + QUGSep.gk F.par k ≤ dKg r0 p g gd (k + 1) :=
    (hgd k).trans (gd_le_dKg r0 p g gd (k + 1))
  have hd' : ((QULfGate.boxRad F γ k : ℕ) : ℤ) + ((QUGSep.gk F.par k : ℕ) : ℤ) ≤
      ((dKg r0 p g gd (k + 1) : ℕ) : ℤ) := by exact_mod_cast hd
  rw [abs_le] at hyx
  have hyL : y.toNat < L := by omega
  have hyy : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
  have h := QULd.mem_inner.1 hx ⟨y.toNat, hyL⟩ (by
      show ((y.toNat : ℕ) : ℤ) ≤ (x.val : ℤ) + ((dKg r0 p g gd (k + 1) : ℕ) : ℤ)
      omega) (by
      show (x.val : ℤ) ≤ ((y.toNat : ℕ) : ℤ) + ((dKg r0 p g gd (k + 1) : ℕ) : ℤ)
      omega)
  have e' : ((⟨y.toNat, hyL⟩ : Fin L).val : ℤ) = y := hyy
  rw [e'] at h
  exact h

end Fam

/-! ## 3. A gate margin forces depth -/

/-- **A family with the gate margin has `Kg (k+1)` inside the inner box of depth `boxRad k + g_k`.** -/
theorem gate_forces_depth {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {Kg : ℕ → Finset (Fin L)}
    (hm : QULfGate.GateMarginF F γ L e Kg) (k : ℕ) :
    Kg (k + 1) ⊆ QULd.inner L (resBox e) (QULfGate.boxRad F γ k + QUGSep.gk F.par k) := by
  intro x hx
  rw [QULd.mem_inner]
  intro y h1 h2
  have hyL := y.2
  refine hm k x hx (y.val : ℤ) (by positivity) (by omega) ?_
  rw [abs_le]
  push_cast at h1 h2 ⊢
  constructor <;> omega

/-- **An inner box is not inside a deeper one** at a key strictly inside `Λ` on the left with room:
the site `lo e + 1 + d` lies in the inner box of depth `d`, and the site `lo e ∉ Q` is within `d'` of
it. -/
theorem inner_not_sub {L : ℕ} {e : CD.Key} {d d' : ℕ} (hlo : 0 ≤ CD.lo e) (hdd : d < d')
    (hroom : CD.lo e + 1 + 2 * (d : ℤ) ≤ CD.hi e) (hL : CD.lo e + 1 + (d : ℤ) < L) :
    ¬ QULd.inner L (resBox e) d ⊆ QULd.inner L (resBox e) d' := by
  intro h
  have hx0 : (((CD.lo e + 1 + d).toNat : ℕ) : ℤ) = CD.lo e + 1 + d := Int.toNat_of_nonneg (by omega)
  have hxL : (CD.lo e + 1 + d).toNat < L := by omega
  have hx : (⟨(CD.lo e + 1 + d).toNat, hxL⟩ : Fin L) ∈ QULd.inner L (resBox e) d := by
    rw [QULd.mem_inner]
    intro y h1 h2
    simp only [resBox, Finset.mem_Icc]
    have h1' : (y.val : ℤ) ≤ (((CD.lo e + 1 + d).toNat : ℕ) : ℤ) + d := h1
    have h2' : (((CD.lo e + 1 + d).toNat : ℕ) : ℤ) ≤ (y.val : ℤ) + d := h2
    constructor <;> omega
  have hy0 : (((CD.lo e).toNat : ℕ) : ℤ) = CD.lo e := Int.toNat_of_nonneg hlo
  have hyL : (CD.lo e).toNat < L := by omega
  have h' := QULd.mem_inner.1 (h hx) ⟨(CD.lo e).toNat, hyL⟩ (by
      show (((CD.lo e).toNat : ℕ) : ℤ) ≤ (((CD.lo e + 1 + d).toNat : ℕ) : ℤ) + (d' : ℤ)
      omega) (by
      show (((CD.lo e + 1 + d).toNat : ℕ) : ℤ) ≤ (((CD.lo e).toNat : ℕ) : ℤ) + (d' : ℤ)
      omega)
  have e' : (((⟨(CD.lo e).toNat, hyL⟩ : Fin L).val : ℕ) : ℤ) = CD.lo e := hy0
  rw [e'] at h'
  simp only [resBox, Finset.mem_Icc] at h'
  omega

/-! ## 4. `GateRest` at `KmT` -/

/-- **`QPLR.GateRest` at the family `KmT`** from the numeric condition `hB` (the depth of `Km k` is at
most the padding of the box of a birth of clock `k`) and QULd's `GateRestD` (`B` meets the volume). -/
theorem gateRest_ofK {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p gd : ℕ → ℕ}
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) gd k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (G : QULd.GateRestD F par' γ) : QPLR.GateRest F par' γ (KmT r0 p (QUGSep.gk F.par) gd) := by
  refine ⟨fun L e r ω H μ j hW β hβ hbox => ⟨G.bvol L e r ω H μ j hW β hβ hbox, ?_⟩⟩
  exact (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti (hB β.k))

/-! ## 5. `PrinRest` at `KT` by diameters -/

/-- **The non-box part of `QPLR.PrinRest` at families with a gate margin**: a diameter bound `Dp j` of
every atom of both runs at the principal's clock `j` (it replaces QULd's `hN`, which no family with a
gate margin satisfies; at clock `0` it is QULd's `diam0`), and EXB's `selFin`, `ctx` (verbatim). -/
structure PrinRestK (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Dp : ℕ → ℕ) : Prop where
  diamW : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QLPass.AllDiam (Dp j) (runT F par' γ L ω μ H j).Y
  diamL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QLPass.AllDiam (Dp j) (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    (Weak.selSet (F.Pr γ (QPLR.wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctx : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) =
        PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)

/-- **`QPLR.PrinRest` at the family `KT`** from `LegalRunHyp`, `PrinRestK` and ONE numeric condition per
clock: the depth of `K j` plus the diameter `Dp j` is at most the depth `reach_{j+1} + 1 + 12 a_{j+1}`
at which the principal's booking is guaranteed (`QULd.book_inner`). The anchor is in the booking by the
state's `Book` (`QULfRun.stInv_runT`), the near atoms are supported on their supports by
`QUDRSupp.supp_rowWit`; no pass hypothesis is read. -/
theorem prinRest_ofK {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hsch : ∀ m, (F.P γ).a m = F.par.a m) {r0 : ℕ} {p g gd Dp : ℕ → ℕ}
    (hN : ∀ j, dK r0 p g gd j + Dp j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (R : PrinRestK F par' γ Dp) :
    QPLR.PrinRest F par' γ (fun L e j => KT r0 p g gd L e j j) := by
  refine ⟨?_, ?_, ?_, R.selFin, R.ctx⟩
  · -- `sub`
    intro L e j x hx
    exact QULd.inner_mem hx
  · -- `prinW`
    intro L e n r ω H μ j hW i hi
    have hd : dK r0 p g gd j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1) :=
      (Nat.le_add_right _ _).trans (hN j)
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact QULd.prin_book_inner hi hd ((QULfRun.stInv_runT hL hW j).book.anchor i)
      · exact QULd.prin_book_inner hi hd hy
    · intro a ha x hx
      rw [QURLNear.mem_near_iff] at ha
      obtain ⟨y, hy⟩ := ha
      rw [Finset.mem_inter] at hy
      obtain ⟨hx1, hx2⟩ := QULd.near_of_diam (R.diamW L e r ω H μ j hW) hy.1 hx
      obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
      exact QULd.prin_inner (m := Dp j) hi (hN j) (by omega) (by omega)
    · intro a _
      exact QLPass.supp_mono ((QUDRSupp.supp_rowWit hL hW j).1 a) Finset.subset_union_left
  · -- `nearL`
    intro L e n r ω H μ j hW i hi
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    rw [hJ]
    intro i' hb a ha x hx
    rw [QURLNear.mem_near_iff, hb] at ha
    obtain ⟨y, hy⟩ := ha
    rw [Finset.mem_inter] at hy
    obtain ⟨hx1, hx2⟩ := QULd.near_of_diam (R.diamL L e r ω H μ j hW) hy.1 hx
    obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
    exact QULd.prin_inner (m := Dp j) hi (hN j) (by omega) (by omega)

end QULk
