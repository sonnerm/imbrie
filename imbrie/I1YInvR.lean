import imbrie.I1YCntNum
import imbrie.I1YInvB
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YRoster
import imbrie.I1YDefs

/-! # I1YInvR · the inventory of the paper's roster from a condition on the parameters (stage Y-3)

Round `i1c`, worker Z2. Log `I1Y_log.md` §3. Sources: `rule_spec.md` 1.3.3 (P1′) (the inventory of the
prefix, regular and pending together, `T_j(w) ≤ D̃_j^w`), 1.1 step 8 and `SB_log.md` §4.2–§5 ((C-pre):
`D̃_pre ≤ D_{−1}`, in Lean `D_{−1} = Dprev 1`); BT §6.

**`invRY_of_cpre`**: if `D̃ := Λ_1 ⋯ Λ_{a_0−1} ≤ P.Dprev 1` with `Λ_j = (24 e j)^{1/j}`
(`I1YCnt.Lam`) and `C_res ≥ 1`, then `InvRY` holds for the paper's roster at **every** sample (the
roster reads only the mask). The constant is explicit:
`log D̃ = Σ_{j=1}^{a_0−1} log(24 e j)/j` (BT's `D̃_{a_0−1}` has `log(4e²c_0(1+c_1)j) = log(8e² j)`; the
Lean count pays `4(2p+1)` per attachment through a site instead of `4w` per anchor, and saves the
factor `1 + c_1`: on the paper's roster the principal and integral coefficients of a split record add
up to `1/m!`). Every name at anchor `y`, grade `p` passes through the site `y`, so the through-site
mass `TM ≤ D̃^p` (`I1YCnt.run_bound`) bounds every clause of (J10), (J10G) at once. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1YInvR

open ImbrieModel PX PX.SB I1ZRoster I1ZDefs I1YRoster I1YDefs I1YInvB I1YCnt
open Birth.Geometry (Ival)
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## Names at an anchor pass through it -/

theorem wz_anchor {x : RT L} (h : KeepZ x) {y : Fin L} (hy : rlo x h = y) {p : ℕ}
    (hp : x.deg = p) : wz p (y.val : ℤ) x = ENNReal.ofReal (x.wt : ℝ) := by
  have hmem : x.visit.Mem (y.val : ℤ) := by
    rw [← hy, rlo_val]; exact ⟨le_rfl, by simp [Ival.hi]⟩
  simp [wz, hp, hmem]

theorem ival_le_trans {I J K : Ival} (h1 : I ≤ J) (h2 : J ≤ K) : I ≤ K := by
  obtain ⟨a, b⟩ := h1
  obtain ⟨c, d⟩ := h2
  exact ⟨le_trans c a, le_trans b d⟩

theorem layer_visit (gs : List (RT L)) (x : RT L) (m : ℕ) : ∀ w ∈ rLayer gs [x] m, x.visit ≤ w.visit := by
  induction m with
  | zero =>
    intro w hw
    rw [show rLayer gs [x] 0 = [x] from rfl, List.mem_singleton] at hw
    subst hw; exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    intro w hw
    obtain ⟨g, -, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨y, hy, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      exact ival_le_trans (ih y hy) (Birth.Geometry.Ival.right_le_hull g.visit y.visit)
    · simp at hw

/-- The members of a pending family contain its origin record's visit. -/
theorem yPrun_visit (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ q ∈ yPrun N mask o L k, ∀ i, q.seed.visit ≤ (q.fam.term i).visit := by
  induction k with
  | zero =>
    intro q hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
    rintro ⟨i, hi⟩
    have : i = 0 := by simpa [RFam.ofList] using hi
    subst this
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp h
      rintro ⟨i, m, j⟩
      have hw := layer_visit (yGens (k + 1) (yRun N mask o L k)) (q0.fam.term i) m _
        (List.get_mem _ j)
      exact ival_le_trans (ih q0 hq0 i) hw
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      rintro ⟨m, j⟩
      have hw := layer_visit (yGens (k + 1) (yRun N mask o L k)) x m _ (List.get_mem _ j)
      exact hw

/-! ## From the through-site mass to the clauses -/

section Clauses
variable (s : RState L) (os : List (ROrig L))

theorem ord_le (y : Fin L) (p : ℕ) (t : Finset (OrdIdxY s))
    (ht : ∀ i ∈ t, rlo _ i.1.2 = y ∧ (ordRT s i.1).deg = p) :
    ∑ i ∈ t, ENNReal.ofReal ((ordRT s i.1).wt : ℝ) ≤ fm (ordFamR s) p (y.val : ℤ) := by
  let e : OrdIdxY s ↪ (ordFamR s).idx :=
    ⟨fun i => i.1.1, fun a b h => Subtype.ext (Subtype.ext h)⟩
  calc ∑ i ∈ t, ENNReal.ofReal ((ordRT s i.1).wt : ℝ)
      = ∑ i ∈ t, wz p (y.val : ℤ) ((ordFamR s).term (e i)) :=
        Finset.sum_congr rfl fun i hi => (wz_anchor i.1.2 (ht i hi).1 (ht i hi).2).symm
    _ = ∑ k ∈ t.map e, wz p (y.val : ℤ) ((ordFamR s).term k) :=
        (Finset.sum_map t e (fun k => wz p (y.val : ℤ) ((ordFamR s).term k))).symm
    _ ≤ fm (ordFamR s) p (y.val : ℤ) := ENNReal.sum_le_tsum _

theorem pos_le (y : Fin L) (p : ℕ) :
    ∑ j, ENNReal.ofReal ((kindY s j).posW y p) ≤ lm s.diagonal p (y.val : ℤ) := by
  rw [Fintype.sum_sum_type]
  have hbare : ∑ b : Fin L ⊕ Fin (L + 1), ENNReal.ofReal ((kindY s (.inl b)).posW y p) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    simp [kindY, AtomKind.posW, AtomKind.toRaw, RawKind.posW]
  rw [hbare, zero_add]
  let e : PosIdxY s ↪ Fin s.diagonal.length := ⟨fun i => i.1.1, fun a b h => Subtype.ext (Subtype.ext h)⟩
  have hterm : ∀ i : PosIdxY s, ENNReal.ofReal ((kindY s (.inr i)).posW y p) ≤
      wz p (y.val : ℤ) (s.diagonal.get (e i)) := by
    intro i
    show ENNReal.ofReal (if rlo _ i.1.2 = y ∧ (posRT s i.1).deg = p then ((posRT s i.1).wt : ℝ) else 0) ≤ _
    split_ifs with h
    · exact le_of_eq (wz_anchor i.1.2 h.1 h.2).symm
    · simp
  calc ∑ i : PosIdxY s, ENNReal.ofReal ((kindY s (.inr i)).posW y p)
      ≤ ∑ i : PosIdxY s, wz p (y.val : ℤ) (s.diagonal.get (e i)) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ k ∈ Finset.univ.map e, wz p (y.val : ℤ) (s.diagonal.get k) :=
        (Finset.sum_map Finset.univ e (fun k => wz p (y.val : ℤ) (s.diagonal.get k))).symm
    _ ≤ ∑ k : Fin s.diagonal.length, wz p (y.val : ℤ) (s.diagonal.get k) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = lm s.diagonal p (y.val : ℤ) := by
        unfold lm
        simp only [List.get_eq_getElem]
        exact Fin.sum_univ_fun_getElem _ _

theorem pend_le (hvis : ∀ r : Fin os.length, ∀ i, (os.get r).seed.visit ≤ ((os.get r).fam.term i).visit)
    (y : Fin L) (p : ℕ) (u : Finset (PendIdxY os)) :
    ∑ q ∈ u, ENNReal.ofReal ((precR os 0 q.1).resW y p) ≤ fm (pendFam os) p (y.val : ℤ) := by
  let e : PendIdxY os ↪ (pendFam os).idx :=
    ⟨fun q => ⟨q.1.1, q.1.2.1⟩, by
      rintro ⟨⟨r, i, hi⟩, hl⟩ ⟨⟨r', i', hi'⟩, hl'⟩ h
      have h1 : r = r' := congrArg Sigma.fst h
      subst h1
      have h2 : i = i' := eq_of_heq (Sigma.ext_iff.mp h).2
      subst h2
      rfl⟩
  have hterm : ∀ q : PendIdxY os, ENNReal.ofReal ((precR os 0 q.1).resW y p) ≤
      wz p (y.val : ℤ) ((pendFam os).term (e q)) := by
    intro q
    unfold PRecord.resW
    split_ifs with h
    · obtain ⟨ha, hg⟩ := h
      have hmem : ((os.get q.1.1).fam.term q.1.2.1).visit.Mem (y.val : ℤ) := by
        have hs : (os.get q.1.1).seed.visit.Mem (y.val : ℤ) := by
          have ha' : rlo _ q.1.2.2 = y := ha
          rw [← ha', rlo_val]; exact ⟨le_rfl, by simp [Ival.hi]⟩
        obtain ⟨a, b⟩ := hvis q.1.1 q.1.2.1
        exact ⟨a.trans hs.1, hs.2.trans b⟩
      have hg' : ((os.get q.1.1).fam.term q.1.2.1).deg = p := hg
      show ENNReal.ofReal (((pendRT os q.1).wt : ℚ) : ℝ) ≤
        wz p (y.val : ℤ) ((os.get q.1.1).fam.term q.1.2.1)
      unfold wz
      split_ifs with hc
      · exact le_rfl
      · exact absurd ⟨hg', hmem⟩ hc
    · simp
  calc ∑ q ∈ u, ENNReal.ofReal ((precR os 0 q.1).resW y p)
      ≤ ∑ q ∈ u, wz p (y.val : ℤ) ((pendFam os).term (e q)) := Finset.sum_le_sum fun q _ => hterm q
    _ = ∑ k ∈ u.map e, wz p (y.val : ℤ) ((pendFam os).term k) :=
        (Finset.sum_map u e (fun k => wz p (y.val : ℤ) ((pendFam os).term k))).symm
    _ ≤ fm (pendFam os) p (y.val : ℤ) := ENNReal.sum_le_tsum _

end Clauses

/-- Real sums of nonnegative terms below `ofReal B`. -/
theorem real_sum_le {ι : Type*} (t : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ t, 0 ≤ f i) {B : ℝ}
    (hB : 0 ≤ B) (h : ∑ i ∈ t, ENNReal.ofReal (f i) ≤ ENNReal.ofReal B) : ∑ i ∈ t, f i ≤ B := by
  rw [← ENNReal.ofReal_sum_of_nonneg hf] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

/-- **InvRY from a through-site bound.** -/
theorem invRY_of_bound {P : Params} {s : RState L} {os : List (ROrig L)} {D : ℝ}
    (hs : SNN s) (hos : ∀ q ∈ os, 0 ≤ q.seed.wt ∧ FNN q.fam)
    (hvis : ∀ r : Fin os.length, ∀ i, (os.get r).seed.visit ≤ ((os.get r).fam.term i).visit)
    (hb : ∀ p z, TM s os p z ≤ ENNReal.ofReal (D ^ p)) (hD0 : 0 ≤ D) (hD : D ≤ P.Dprev 1)
    (hC : 1 ≤ P.Cres) : InvRY P s os := by
  have hDp : ∀ p : ℕ, D ^ p ≤ P.Dprev 1 ^ p := fun p => pow_le_pow_left₀ hD0 hD p
  have hord_nn : ∀ i : OrdIdxY s, (0 : ℝ) ≤ ((ordRT s i.1).wt : ℝ) := fun i => by
    have := I1YInvA.ordFamR_nonneg L s hs i.1.1; exact_mod_cast this
  have hpend_nn : ∀ q : PendIdxY os, (0 : ℝ) ≤ ((pendRT os q.1).wt : ℝ) := fun q => by
    have := (hos _ (List.get_mem _ q.1.1)).2 q.1.2.1; exact_mod_cast this
  have hres_nn : ∀ (y : Fin L) (p : ℕ) (q : PendIdxY os), 0 ≤ (precR os 0 q.1).resW y p := by
    intro y p q; unfold PRecord.resW; split_ifs
    · exact hpend_nn q
    · exact le_rfl
  have hfam : ∀ p (y : Fin L), fm (ordFamR s) p (y.val : ℤ) + fm (pendFam os) p (y.val : ℤ) ≤
      ENNReal.ofReal (D ^ p) := by
    intro p y
    refine le_trans ?_ (hb p y.val)
    unfold TM ordFamR
    rw [fm_add, fm_ofList]
    calc lm s.regular p y + fm (rTailFam s.tail) p y + fm (pendFam os) p y
        ≤ lm s.diagonal p y + (lm s.regular p y + fm (rTailFam s.tail) p y) +
          fm (pendFam os) p y := add_le_add le_add_self le_rfl
      _ = _ := by ring
  have hpend : ∀ p (y : Fin L) (u : Finset (PendIdxY os)),
      ∑ q ∈ u, (precR os 0 q.1).resW y p ≤ D ^ p := by
    intro p y u
    apply real_sum_le u (fun q _ => hres_nn y p q) (pow_nonneg hD0 p)
    exact (pend_le os hvis y p u).trans (le_trans le_add_self (hfam p y))
  have htsum : ∀ (y : Fin L) (p : ℕ), ∑' q : PendIdxY os, (precR os 0 q.1).resW y p ≤ D ^ p :=
    fun y p => tsum_le_of_sum_le' (pow_nonneg hD0 p) (hpend p y)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y p t ht
    refine le_trans ?_ (hDp p)
    apply real_sum_le t (fun i _ => hord_nn i) (pow_nonneg hD0 p)
    exact (ord_le s y p t ht).trans (le_trans le_self_add (hfam p y))
  · intro y p
    refine le_trans ?_ (hDp p)
    have hnn : ∀ j ∈ (Finset.univ : Finset ((Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY s)),
        0 ≤ (kindY s j).posW y p := by
      rintro (b | i) -
      · simp [kindY, AtomKind.posW, AtomKind.toRaw, RawKind.posW]
      · show 0 ≤ (if rlo _ i.1.2 = y ∧ (posRT s i.1).deg = p then ((posRT s i.1).wt : ℝ) else 0)
        split_ifs
        · have := hs.1 _ (List.get_mem _ i.1.1); exact_mod_cast this
        · exact le_rfl
    apply real_sum_le _ hnn (pow_nonneg hD0 p)
    refine (pos_le s y p).trans (le_trans ?_ (hb p y.val))
    unfold TM
    exact le_add_right (le_add_right (le_add_right le_rfl))
  · intro y p
    refine (htsum y p).trans (le_trans (hDp p) ?_)
    have h1 : (1 : ℝ) ≤ (1 + (p : ℝ)) ^ 5 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) p])
    have h2 : (0 : ℝ) ≤ P.Dprev 1 ^ p := (pow_nonneg hD0 p).trans (hDp p)
    have h3 : 1 ≤ P.Cres * (1 + (p : ℝ)) ^ 5 := by nlinarith
    nlinarith
  · intro y p t u ht hu
    refine le_trans ?_ (hDp p)
    have hu' : ∑ q ∈ u, ENNReal.ofReal ((pendRT os q.1).wt : ℝ) =
        ∑ q ∈ u, ENNReal.ofReal ((precR os 0 q.1).resW y p) := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨h1, h2, -⟩ := hu q hq
      unfold PRecord.resW
      split_ifs with hc
      · rfl
      · exact absurd ⟨h1, h2⟩ hc
    have ht0 : 0 ≤ ∑ i ∈ t, ((ordRT s i.1).wt : ℝ) := Finset.sum_nonneg fun i _ => hord_nn i
    have hu0 : 0 ≤ ∑ q ∈ u, ((pendRT os q.1).wt : ℝ) := Finset.sum_nonneg fun q _ => hpend_nn q
    have hsum : ENNReal.ofReal (∑ i ∈ t, ((ordRT s i.1).wt : ℝ) + ∑ q ∈ u, ((pendRT os q.1).wt : ℝ)) ≤
        ENNReal.ofReal (D ^ p) := by
      rw [ENNReal.ofReal_add ht0 hu0, ENNReal.ofReal_sum_of_nonneg (fun i _ => hord_nn i),
        ENNReal.ofReal_sum_of_nonneg (fun q _ => hpend_nn q), hu']
      exact (add_le_add (ord_le s y p t ht) (pend_le os hvis y p u)).trans (hfam p y)
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hD0 p)).mp hsum
  · intro y p _
    exact (htsum y p).trans (hDp p)

/-! ## The headline -/

/-- **The inventory constant** `D̃ = Λ_1 ⋯ Λ_{a_0−1}`, `Λ_j = (24 e j)^{1/j}` (`K P = a_0 − 1`). -/
def Dpre (P : Params) : ℝ := Dt Lam (K P)

theorem Dpre_one_le (P : Params) : 1 ≤ Dpre P := Dt_one_le Lam (fun _ hj => (numOK hj).1) _

/-- **The count**: the paper's roster weighs `≤ D̃^p` at every grade `p` and site, every mask. -/
theorem tm_bound (P : Params) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) :
    ∀ p z, TM (yOut P μ o L) (yOrigs P μ o L) p z ≤ ENNReal.ofReal (Dpre P ^ p) :=
  run_bound (K P) μ o (fun _ hj => numOK hj) (K P)

/-- **The inventory of the paper's roster under (C-pre) `D̃ ≤ Dprev 1`** (and `C_res ≥ 1`), for every
mask, offset and volume. -/
theorem invRY_of_cpre {P : Params} (μ : ℤ → Bool) (o : ℤ) (L : ℕ) (hD : Dpre P ≤ P.Dprev 1)
    (hC : 1 ≤ P.Cres) : InvRY P (yOut P μ o L) (yOrigs P μ o L) :=
  invRY_of_bound (yRun_nonneg (K P) μ o (K P)) (yPrun_nonneg (K P) μ o (K P))
    (fun r i => yPrun_visit (K P) μ o (K P) _ (List.get_mem _ r) i) (tm_bound P μ o L)
    (le_trans zero_le_one (Dpre_one_le P)) hD hC

/-- The same at a sample (the hypothesis of `I1YInvB.startY_inv`). -/
theorem invRY_sample {P : Params} (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (hD : Dpre P ≤ P.Dprev 1) (hC : 1 ≤ P.Cres) :
    InvRY P (sOutY P n ω o L) (sOrigsY P n ω o L) :=
  invRY_of_cpre (mask n ω) o L hD hC

end I1YInvR
