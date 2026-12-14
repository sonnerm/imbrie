import imbrie.QULocShell
import imbrie.QUGSepT1
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def

/-! # QULfGate · the gate margin along the completed run (worker QULf; log `QU_LF_log.md` §2)

`QU_RL_log.md` §5: in a row witness only births whose box `Q_β` leaves `Q` can have gate below one;
inside `Q` the birth test `GapOK` gives gate one. Here, as Lean theorems, at every clock:

* `gt_cases`: the stored gate of a quantum interval at clock `k` of `wRunC` is `1`, or the gate
  (`birthGate`) of a birth of an earlier clock `k' < k` with that quantum interval, read at the state
  after the pass of clock `k'` (gates are fixed at birth and never recomputed);
* `gated_leaves_gen` (any run), **`gated_leaves`** (the witness's run, from `BirthTestsIn`): a stored gate
  `≠ 1` at clock `k` is the gate of a birth of a clock `k' < k` whose box leaves `Q`;
* `box_sub`: geometry of `boxOf`: a box around a guard with a site `x` whose `r + |S|` neighbourhood (in
  `Λ`) lies in `Q` lies in `Q`;
* `GateMarginF` (a margin of a box family: the `boxRad k + g_k` neighbourhood in `Λ` of every site of
  `K (k+1)` lies in `Q`), **`gated_miss`**: at a row witness, every current core of gate `≠ 1` at clock `k`
  misses `K k`, for every `k` (the cores do not move; `K` decreases);
* **`hg_of_miss`**: with `AllClos (Km k) (K k)` at the state, every core meeting `recClos` of a record
  booked inside `Km k` has gate one: the hypothesis `hg` of `QULfLG.lg_dt` / `QULocShell.lg_wf`.

So the margin survives the propagation over later clocks: the cores of gate `< 1` never move (their
quantum intervals are fixed, their gates are fixed at birth), cells and guards growing later do not
move them, and the closure of a record booked inside `Km k` is controlled by `AllClos (Km k) (K k)`,
a per-clock statement on the state (`CClock.val.clos`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULfGate

open ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1WRun PX.FC QPRun QPT1Def

variable {L : ℕ}

/-! ## 1. Where a stored gate comes from -/

/-- `setGates_of_mem` with the quantum interval of the birth in the conclusion. -/
theorem setGates_mem (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ) (key : PP.Iv),
      (∃ q ∈ bs, q.2.1 = key) →
        ∃ q ∈ bs, q.2.1 = key ∧ setGates W ω o Z gt bs key = birthGate W ω o Z q := by
  intro bs
  induction bs with
  | nil => intro gt key h; obtain ⟨q, hq, -⟩ := h; exact absurd hq List.not_mem_nil
  | cons q bs ih =>
    intro gt key h
    show ∃ q' ∈ q :: bs, q'.2.1 = key ∧
      setGates W ω o Z (Function.update gt q.2.1 (birthGate W ω o Z q)) bs key = birthGate W ω o Z q'
    by_cases hb : ∃ q' ∈ bs, q'.2.1 = key
    · obtain ⟨q', hq', hk, he⟩ := ih _ key hb
      exact ⟨q', List.mem_cons_of_mem _ hq', hk, he⟩
    · push Not at hb
      obtain ⟨q0, hq0, he⟩ := h
      rcases List.mem_cons.mp hq0 with rfl | hq0
      · refine ⟨q0, List.mem_cons_self, he, ?_⟩
        rw [I1WAgree.setGates_of_not_mem W ω o Z bs _ key hb, ← he, Function.update_self]
      · exact absurd he (hb q0 hq0)

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The stored gates of `wRunC`**: at clock `k` the gate of a quantum interval `B` is `1` (never
set), or the gate of a birth of an earlier clock with quantum interval `B`, read at the state after
the completed pass of that clock. -/
theorem gt_cases : ∀ (k : ℕ) (B : PP.Iv),
    ((wRunC par W D ω o Y0 F0 H k).gt B).1 = 1 ∨
      ∃ k' < k, ∃ q ∈ birthsAt H k', q.2.1 = B ∧
        (wRunC par W D ω o Y0 F0 H k).gt B =
          birthGate W ω o (wPassC par W (wRunC par W D ω o Y0 F0 H k')) q := by
  intro k
  induction k with
  | zero => intro B; left; rfl
  | succ k ih =>
    intro B
    have hgt : (wRunC par W D ω o Y0 F0 H (k + 1)).gt =
        setGates W ω o (wPassC par W (wRunC par W D ω o Y0 F0 H k))
          (wRunC par W D ω o Y0 F0 H k).gt (birthsAt H k) := rfl
    rw [hgt]
    by_cases hb : ∃ q ∈ birthsAt H k, q.2.1 = B
    · obtain ⟨q, hq, hqB, he⟩ := setGates_mem W ω o _ (birthsAt H k) _ B hb
      exact Or.inr ⟨k, Nat.lt_succ_self k, q, hq, hqB, he⟩
    · push Not at hb
      rw [I1WAgree.setGates_of_not_mem W ω o _ (birthsAt H k) _ B hb]
      rcases ih B with h | ⟨k', hk', q, hq, hqB, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨k', by omega, q, hq, hqB, he⟩

/-- **A stored gate below one comes from a birth whose box leaves `Q`** (any run), when every birth
whose box lies in `Q` has gate one at the run's own state. -/
theorem gated_leaves_gen (Q : Finset ℤ)
    (hin : ∀ k', ∀ q ∈ birthsAt H k',
      (boxS W.bp W.P o L (wPassC par W (wRunC par W D ω o Y0 F0 H k')).st.k q.2.2).sites ⊆ Q →
        (birthGate W ω o (wPassC par W (wRunC par W D ω o Y0 F0 H k')) q).1 = 1)
    (k : ℕ) (B : PP.Iv) (hB : ((wRunC par W D ω o Y0 F0 H k).gt B).1 ≠ 1) :
    ∃ k' < k, ∃ q ∈ birthsAt H k', q.2.1 = B ∧
      ¬ (boxS W.bp W.P o L (wPassC par W (wRunC par W D ω o Y0 F0 H k')).st.k q.2.2).sites ⊆ Q := by
  rcases gt_cases par W D ω o Y0 F0 H k B with h | ⟨k', hk', q, hq, hqB, he⟩
  · exact absurd h hB
  · refine ⟨k', hk', q, hq, hqB, fun hsub => hB ?_⟩
    rw [he]
    exact hin k' q hq hsub

end Run

/-- **At a row witness, a stored gate below one comes from a birth whose box leaves `Q`**
(`BirthTestsIn` and `I1WAgree.birthGate_one`, with `ϑ = 1` on `(−∞, 1/4]`, a field of
`I1FRun.Params`). -/
theorem gated_leaves {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (k : ℕ) (B : PP.Iv) (hB : ((runT F par' γ L ω μ H k).gt B).1 ≠ 1) :
    ∃ k' < k, ∃ q ∈ birthsAt H k', q.2.1 = B ∧
      ¬ (boxS F.bp (F.Pr γ ω) 0 L (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')).st.k
        q.2.2).sites ⊆ resBox e :=
  gated_leaves_gen par' (WT F par' γ ω) (F.D L) ω 0 _ I1Geom.reg0 H (resBox e)
    (fun k' q hq hsub => I1WAgree.birthGate_one par'.ϑ_one (hW.2.2.2.1 k' q hq hsub)) k B hB

/-! ## 2. Geometry of the boxes -/

/-- **A box around a guard lies in `Q`** if some site `x` of the guard (in `Λ`) has its
`r + (S.hi − S.lo)` neighbourhood in `Λ = [0, L − 1]` inside `Q`. -/
theorem box_sub {S : PP.Iv} {r : ℕ} {Q : Finset ℤ} {x : Fin L} (hx : x ∈ RS.clip L S)
    (hQ : ∀ y : ℤ, 0 ≤ y → y ≤ (L : ℤ) - 1 → |y - (x : ℤ)| ≤ (r : ℤ) + (S.hi - S.lo) → y ∈ Q) :
    (boxOf 0 L S r).sites ⊆ Q := by
  rw [RS.mem_clip] at hx
  have hxL : (x : ℤ) ≤ (L : ℤ) - 1 := by have := x.2; omega
  have hS := S.le
  intro y hy
  have hy' : (boxOf 0 L S r).lo ≤ y ∧ y ≤ (boxOf 0 L S r).hi := Finset.mem_Icc.1 hy
  rw [QPKeys.boxOf_lo, QPKeys.boxOf_hi] at hy'
  refine hQ y (by omega) (by omega) ?_
  rw [abs_le]
  constructor <;> omega

/-! ## 3. The margin of a box family, and the cores of gate below one -/

/-- The box radius of a birth of history clock `k` (PX clock `k + 1`; `I1WRun.boxS`). -/
def boxRad (F : RuleFam) (γ : ℝ) (k : ℕ) : ℕ :=
  F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3)

/-- **The gate margin of a box family** at a key: for every history clock `k`, the
`boxRad k + g_k` neighbourhood in `Λ` of every site of `K (k+1)` lies in `Q = resBox e`
(`g_k = ⌊G a_k⌋`, (A5)). A condition on the family, as `QUGSep.Margin`. -/
def GateMarginF (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (K : ℕ → Finset (Fin L)) : Prop :=
  ∀ k, ∀ x ∈ K (k + 1), ∀ y : ℤ, 0 ≤ y → y ≤ (L : ℤ) - 1 →
    |y - (x : ℤ)| ≤ (boxRad F γ k : ℤ) + (QUGSep.gk F.par k : ℤ) → y ∈ resBox e

/-- The box of a birth of history clock `k'` on the witness's run has radius `boxRad k'`. -/
theorem boxS_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {μ : ℤ → Bool}
    {H : I1Hist.Hist} (k' : ℕ) (S : PP.Iv) :
    boxS F.bp (F.Pr γ ω) 0 L (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')).st.k S =
      boxOf 0 L S (boxRad F γ k') := by
  have hk : (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')).st.k = k' + 1 := by
    have h := QPLR.wRunC_clock par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k'
    have h1 : (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)).st.k = 1 := rfl
    show (wRunC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H k').Y.st.k = k' + 1
    rw [h, h1]
    omega
  rw [hk]
  rfl

/-- **At a row witness, every current core of gate below one misses `K k`**, at every clock `k`, for
a decreasing box family with the gate margin. -/
theorem gated_miss {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j)
    {K : ℕ → Finset (Fin L)} (hK : ∀ k, K (k + 1) ⊆ K k) (hm : GateMarginF F γ L e K) (k : ℕ) :
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runT F par' γ L ω μ H k).F (runT F par' γ L ω μ H k).gt,
      c.2 ≠ 1 → Disjoint c.1 (K k) := by
  intro c hc hne
  obtain ⟨Pc, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨k', hk', q, hq, hqB, hbox⟩ := gated_leaves hW k Pc.iv hne
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  have hBS : β.B.Sub β.S := (hW.2.1.recs β hβ).BS
  have hlen : β.S.len ≤ QUGSep.gk F.par β.k := QUGSep.glen_wit hW hβ
  have hanti : K k ⊆ K (k' + 1) := by
    have : ∀ n, K (k' + 1 + n) ⊆ K (k' + 1) := by
      intro n
      induction n with
      | zero => exact Finset.Subset.refl _
      | succ n ih => exact (hK _).trans ih
    have e := this (k - (k' + 1))
    rwa [show k' + 1 + (k - (k' + 1)) = k by omega] at e
  rw [Finset.disjoint_left]
  intro x hxB hxK
  apply hbox
  rw [boxS_runT]
  have hxB' : x ∈ RS.clip L β.B := by
    show x ∈ RS.clip L β.B
    simpa [← hqB] using hxB
  have hxS : x ∈ RS.clip L β.S := RS.clip_mono hBS hxB'
  show (boxOf 0 L β.S (boxRad F γ k')).sites ⊆ resBox e
  refine box_sub hxS fun y hy0 hy1 hyx => ?_
  refine hm k' x (hanti hxK) y hy0 hy1 (le_trans hyx ?_)
  have h1 : β.S.hi - β.S.lo + 1 ≤ (QUGSep.gk F.par β.k : ℤ) := QUGSep.len_le hlen
  rw [hβk] at h1
  omega

/-! ## 4. The hypothesis of the local Lemma G -/

/-- **`hg` of `QULfLG.lg_dt` from the margin**: if every core of gate below one misses `K`, and every
atom whose booking meets `Km ⊆ K` lies in `K` (`AllClos Km K`), then every core meeting the closure of
a record booked inside `Km` has gate one. -/
theorem hg_of_miss {Y : GState L} {cs : I1WPrim.Units L} {Km K : Finset (Fin L)}
    (hmiss : ∀ c ∈ cs, c.2 ≠ 1 → Disjoint c.1 K) (hcl : QLShell.AllClos Km K Y)
    (hb : I1RPShell.Book Y) (hKm : Km ⊆ K) :
    ∀ i, Y.st.part.phys (Y.st.ord.entry i).book ⊆ Km →
      ∀ c ∈ cs, (c.1 ∩ QULocShell.recClos Y i).Nonempty → c.2 = 1 := by
  intro i hi c hc hne
  by_contra h1
  have hsub : QULocShell.recClos Y i ⊆ K := by
    refine Finset.union_subset ?_ ?_
    · refine Finset.insert_subset (hKm (hi (hb.anchor i))) (hi.trans hKm)
    · refine Finset.biUnion_subset.2 fun j hj => hcl j ?_
      obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hj).2
      exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1, hi (Finset.mem_inter.1 hy).2⟩⟩
  obtain ⟨y, hy⟩ := hne
  exact Finset.disjoint_left.mp (hmiss c hc h1) (Finset.mem_inter.1 hy).1
    (hsub (Finset.mem_inter.1 hy).2)

end QULfGate
