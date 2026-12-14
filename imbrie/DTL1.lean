import imbrie.DTList
import imbrie.I1KSplitAux
import imbrie.I1FTens
import imbrie.I1FCalc
import imbrie.I1FEmb
import imbrie.I1FEmbZ
import imbrie.I1FRun
import imbrie.I1TCover
import imbrie.I1VFrame

/-!
# DTL1 · item L1 of the DT round: `tmapL_diag`

Design: `DT_design.md` §2. Log: `DT_L_log.md`.

The invariant after `k` cores (`BlkInv V cl k Y`): `P_z Y P_{z'} = 0` whenever `z, z'` differ on the
processed sites `A_k = pre cl k`, with `P_z = V^* |z⟩⟨z| V` (`Pz`). It holds after the free pinching
(`blk_zero`), is carried by every `T_B` (`blk_step`: the Schur part by the gap clause, the `τ_B` part by
the rank-one prefix projectors), and at the end (`A_r = Λ`) it says that `V (·) V^*` is diagonal.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace PX.DT

open Matrix MBL I1FTens I1FCalc I1FEmb I1FEmbZ I1FRun I1TCover

variable {L : ℕ}

/-! ## `zproj` and `wproj` -/

theorem zproj_eq_diagonal (n : Finset (Fin L)) (σ : Cfg n) :
    zproj n σ = diagonal fun s => if rs n s = σ then 1 else 0 := by
  ext s t
  rw [zproj_apply, diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

theorem wproj_eq (z : Config L) :
    I1VFrame.wproj z = diagonal fun s => if s = z then (1 : ℂ) else 0 := rfl

theorem wproj_mul_zproj (z : Config L) (n : Finset (Fin L)) (σ : Cfg n) :
    I1VFrame.wproj z * zproj n σ = if rs n z = σ then I1VFrame.wproj z else 0 := by
  rw [zproj_eq_diagonal, wproj_eq, diagonal_mul_diagonal]
  split_ifs with h
  · congr 1
    funext s
    by_cases hs : s = z
    · subst hs
      simp [h]
    · simp [hs]
  · rw [← diagonal_zero]
    congr 1
    funext s
    by_cases hs : s = z
    · subst hs
      simp [h]
    · simp [hs]

theorem zproj_mul_wproj (z : Config L) (n : Finset (Fin L)) (σ : Cfg n) :
    zproj n σ * I1VFrame.wproj z = if rs n z = σ then I1VFrame.wproj z else 0 := by
  rw [← wproj_mul_zproj, zproj_eq_diagonal, wproj_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext s
  ring

theorem zproj_eq_sum (n : Finset (Fin L)) (σ : Cfg n) :
    zproj n σ = ∑ z, if rs n z = σ then I1VFrame.wproj z else 0 := by
  have h : ∀ z : Config L, (if rs n z = σ then I1VFrame.wproj z else 0) =
      (if rs n z = σ then (1 : ℂ) else 0) • I1VFrame.wproj z := by
    intro z
    split_ifs <;> simp
  simp only [h]
  rw [zproj_eq_diagonal, I1VFrame.diag_eq_sum (isDiag_diagonal _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [diagonal_apply_eq]

theorem zproj_pinch_zproj (F : Finset (Fin L)) {σ σ' : Cfg F} (hσ : σ ≠ σ') (A : Op L) :
    zproj F σ * I1FTens.pinch F A * zproj F σ' = 0 := by
  ext a b
  rw [zproj_eq_diagonal, zproj_eq_diagonal, mul_diagonal, diagonal_mul, pinch_apply,
    Matrix.zero_apply]
  by_cases ha : rs F a = σ
  · by_cases hb : rs F b = σ'
    · have : ¬ ∀ j ∈ F, a j = b j := by
        intro hab
        apply hσ
        rw [← ha, ← hb]
        funext i
        exact hab i.1 i.2
      simp [this]
    · simp [hb]
  · simp [ha]

theorem wproj_entry (M : Op L) (z z' : Config L) :
    (I1VFrame.wproj z * M * I1VFrame.wproj z') z z' = M z z' := by
  rw [wproj_eq, wproj_eq, mul_diagonal, diagonal_mul]
  simp

/-! ## A unitary frame -/

section Frame
variable {V : Op L}

theorem sV (hV : V ∈ unitaryGroup (Config L) ℂ) : star V * V = 1 := Unitary.star_mul_self_of_mem hV

theorem Vs (hV : V ∈ unitaryGroup (Config L) ℂ) : V * star V = 1 := Unitary.mul_star_self_of_mem hV

theorem conj_mul (hV : V ∈ unitaryGroup (Config L) ℂ) (A B : Op L) :
    star V * A * V * (star V * B * V) = star V * (A * B) * V := by
  calc star V * A * V * (star V * B * V) = star V * A * (V * star V) * B * V := by
        simp only [mul_assoc]
    _ = star V * (A * B) * V := by rw [Vs hV, mul_one, mul_assoc (star V) A B]

/-- `P_z = V^* |z⟩⟨z| V`. -/
def Pz (V : Op L) (z : Config L) : Op L := star V * I1VFrame.wproj z * V

theorem Pz_eq_pzU (hV : V ∈ unitaryGroup (Config L) ℂ) (z : Config L) :
    I1KSplitAux.pzU ⟨V, hV⟩ z = Pz V z := rfl

theorem sum_Pz (hV : V ∈ unitaryGroup (Config L) ℂ) : ∑ z, Pz V z = 1 := by
  simp only [← Pz_eq_pzU hV]
  exact (I1KSplitAux.pzU_isRes _).sum

theorem commute_conj_diag (hV : V ∈ unitaryGroup (Config L) ℂ) (d d' : Config L → ℂ) :
    Commute (star V * diagonal d * V) (star V * diagonal d' * V) := by
  show _ * _ = _ * _
  rw [conj_mul hV, conj_mul hV, diagonal_mul_diagonal, diagonal_mul_diagonal,
    show (fun i => d i * d' i) = (fun i => d' i * d i) from funext fun i => mul_comm _ _]

theorem conj_diag_herm (d : Config L → ℝ) :
    (star V * diagonal (fun s => ((d s : ℝ) : ℂ)) * V).IsHermitian := by
  have hd : (diagonal (fun s => ((d s : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1
    funext s
    simp
  exact isHermitian_conjTranspose_mul_mul V hd

end Frame

/-! ## The processed sites -/

theorem pre_succ {cl : List (I1FRun.Core L)} {k : ℕ} (hk : k < cl.length) :
    pre cl (k + 1) = pre cl k ∪ (cl[k]).B := by
  simp [pre, List.getElem?_eq_getElem hk]

theorem pre_sub_succ (cl : List (I1FRun.Core L)) (k : ℕ) : pre cl k ⊆ pre cl (k + 1) := by
  simp only [pre]
  exact subset_union_left

theorem mem_pre {cl : List (I1FRun.Core L)} {k : ℕ} {i : Fin L} :
    i ∈ pre cl k ↔ i ∈ freeL cl ∨ ∃ j, ∃ hj : j < cl.length, j < k ∧ i ∈ (cl[j]).B := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    by_cases hk : k < cl.length
    · rw [pre_succ hk, mem_union, ih]
      constructor
      · rintro ((h | ⟨j, hj, hjk, hi⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, by omega, hi⟩
        · exact Or.inr ⟨k, hk, by omega, h⟩
      · rintro (h | ⟨j, hj, hjk, hi⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
          · exact Or.inl (Or.inr ⟨j, hj, h, hi⟩)
          · subst h
            exact Or.inr hi
    · have : pre cl (k + 1) = pre cl k := by
        simp [pre, List.getElem?_eq_none (by omega : cl.length ≤ k)]
      rw [this, ih]
      constructor
      · rintro (h | ⟨j, hj, hjk, hi⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, by omega, hi⟩
      · rintro (h | ⟨j, hj, hjk, hi⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, by omega, hi⟩

theorem mem_pre_length (cl : List (I1FRun.Core L)) (i : Fin L) : i ∈ pre cl cl.length := by
  rw [mem_pre]
  by_cases hf : i ∈ freeL cl
  · exact Or.inl hf
  · right
    simp only [freeL, mem_filter, mem_univ, true_and] at hf
    push Not at hf
    obtain ⟨P, hP, hi⟩ := hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    exact ⟨j, hj, hj, hi⟩

theorem disjoint_pre {cl : List (I1FRun.Core L)} (hd : cl.Pairwise fun P Q => Disjoint P.B Q.B)
    {k : ℕ} (hk : k < cl.length) : Disjoint (pre cl k) (cl[k]).B := by
  rw [Finset.disjoint_left]
  intro i hi hiB
  rcases mem_pre.mp hi with h | ⟨j, hj, hjk, hij⟩
  · simp only [freeL, mem_filter, mem_univ, true_and] at h
    exact h _ (List.getElem_mem hk) hiB
  · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j k hj hk hjk) hij hiB

/-! ## Traces of operators of a set of sites -/

theorem tau_zero' (X : Finset (Fin L)) : tau X (0 : Op L) = 0 := by
  simpa using tau_smul X 0 (0 : Op L)

/-! ## The functional calculus between two resolution projectors -/

theorem calcR_sandwich {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} [Fintype ι] {Q : ι → R}
    (hQ : IsRes Q) (lam : ι → ℝ) (φ : ℝ → ℂ) (X : R) (a b : ι) :
    Q a * calcR Q lam φ X * Q b = φ (lam a - lam b) • (Q a * X * Q b) := by
  unfold calcR
  have hterm : ∀ i j, Q a * (φ (lam i - lam j) • (Q i * X * Q j)) * Q b =
      φ (lam i - lam j) • ((Q a * Q i) * X * (Q j * Q b)) := by
    intro i j
    rw [mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
  simp only [Finset.mul_sum, Finset.sum_mul, hterm]
  rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun j _ => by
      rw [hQ.orth a i (Ne.symm hi), zero_mul, zero_mul, smul_zero])
    (fun h => absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun j _ hj => by rw [hQ.orth j b hj, mul_zero, smul_zero])
    (fun h => absurd (Finset.mem_univ b) h)]
  rw [hQ.idem, hQ.idem]

/-! ## The prefix projectors -/

section Res
variable {V : Op L} {cl : List (I1FRun.Core L)} {e : ℕ → Config L → ℝ}

theorem Pz_mul_preProj (hV : V ∈ unitaryGroup (Config L) ℂ) (z : Config L) (k : ℕ)
    (s : Cfg (pre cl k)) :
    Pz V z * preProj V cl k s = if rs (pre cl k) z = s then Pz V z else 0 := by
  unfold Pz preProj
  rw [conj_mul hV, wproj_mul_zproj]
  split_ifs <;> simp

theorem preProj_mul_Pz (hV : V ∈ unitaryGroup (Config L) ℂ) (z : Config L) (k : ℕ)
    (s : Cfg (pre cl k)) :
    preProj V cl k s * Pz V z = if rs (pre cl k) z = s then Pz V z else 0 := by
  unfold Pz preProj
  rw [conj_mul hV, zproj_mul_wproj]
  split_ifs <;> simp

theorem Pz_mul_preProj_self (hV : V ∈ unitaryGroup (Config L) ℂ) (z : Config L) (k : ℕ) :
    Pz V z * preProj V cl k (rs (pre cl k) z) = Pz V z := by
  rw [Pz_mul_preProj hV]; simp

theorem preProj_mul_Pz_self (hV : V ∈ unitaryGroup (Config L) ℂ) (z : Config L) (k : ℕ) :
    preProj V cl k (rs (pre cl k) z) * Pz V z = Pz V z := by
  rw [preProj_mul_Pz hV]; simp

theorem preProj_eq_sum (k : ℕ) (s : Cfg (pre cl k)) :
    preProj V cl k s = ∑ z, if rs (pre cl k) z = s then Pz V z else 0 := by
  unfold preProj
  rw [zproj_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [Pz]

theorem preProj_orth (hV : V ∈ unitaryGroup (Config L) ℂ) (k : ℕ) {s s' : Cfg (pre cl k)}
    (h : s ≠ s') : preProj V cl k s * preProj V cl k s' = 0 := by
  unfold preProj
  rw [conj_mul hV, (zproj_isRes _).orth s s' h, mul_zero, zero_mul]

theorem preProj_zero (h : FrameRes V cl e) (s : Cfg (pre cl 0)) :
    preProj V cl 0 s = zproj (freeL cl) s := by
  have hc : Commute V (zproj (freeL cl) s) := commute_zproj h.free s
  show star V * zproj (freeL cl) s * V = zproj (freeL cl) s
  rw [mul_assoc, ← hc.eq, ← mul_assoc, sV h.unit, one_mul]

/-! ## The invariant -/

/-- **Block diagonal along `A_k`**: `P_z Y P_{z'} = 0` when `z, z'` differ on `A_k`. -/
def BlkInv (V : Op L) (cl : List (I1FRun.Core L)) (k : ℕ) (Y : Op L) : Prop :=
  ∀ z z' : Config L, rs (pre cl k) z ≠ rs (pre cl k) z' → Pz V z * Y * Pz V z' = 0

theorem BlkInv.preProj {k : ℕ} {Y : Op L} (hY : BlkInv V cl k Y) {s s' : Cfg (pre cl k)}
    (hss : s ≠ s') : preProj V cl k s * Y * preProj V cl k s' = 0 := by
  rw [preProj_eq_sum, preProj_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
  split_ifs with h1 h2 <;> try simp only [zero_mul, mul_zero]
  exact hY z' z (by rw [h1, h2]; exact hss)

theorem blk_zero (h : FrameRes V cl e) (Φ : Op L) : BlkInv V cl 0 (I1FTens.pinch (freeL cl) Φ) := by
  intro z z' hzz
  have hV := h.unit
  calc Pz V z * I1FTens.pinch (freeL cl) Φ * Pz V z'
      = (Pz V z * preProj V cl 0 (rs (pre cl 0) z)) * I1FTens.pinch (freeL cl) Φ *
          (preProj V cl 0 (rs (pre cl 0) z') * Pz V z') := by
        rw [Pz_mul_preProj_self hV, preProj_mul_Pz_self hV]
    _ = Pz V z * (zproj (freeL cl) (rs (pre cl 0) z) * I1FTens.pinch (freeL cl) Φ *
          zproj (freeL cl) (rs (pre cl 0) z')) * Pz V z' := by
        rw [preProj_zero h, preProj_zero h]
        simp only [mul_assoc]
    _ = 0 := by
        rw [zproj_pinch_zproj (freeL cl) hzz, mul_zero, zero_mul]

theorem blk_step (par : I1FRun.Params) (h : FrameRes V cl e) {k : ℕ} (hk : k < cl.length)
    {Y : Op L} (hY : BlkInv V cl k Y) : BlkInv V cl (k + 1) (Tcore par (cl[k]) Y) := by
  intro z z' hzz
  have hV := h.unit
  have hsucc := pre_succ hk
  have hdis := disjoint_pre h.disj hk
  have hKres : (cl[k]).K = resOp (I1KSplitAux.pzU ⟨V, hV⟩) (e k) := by
    rw [h.K k hk]
    exact I1KSplitAux.physU_diagonal ⟨V, hV⟩ (e k)
  have hcalc := adFun_eq (I1KSplitAux.pzU_isRes ⟨V, hV⟩) (I1KSplitAux.pzU_star _) (e k) hKres
    (fun x => (par.ψ (x / (cl[k]).g) : ℂ)) Y
  have hsand := calcR_sandwich (I1KSplitAux.pzU_isRes ⟨V, hV⟩) (e k)
    (fun x => (par.ψ (x / (cl[k]).g) : ℂ)) Y z z'
  rw [Pz_eq_pzU hV, Pz_eq_pzU hV] at hsand
  -- the Schur part
  have key1 : ((cl[k]).χ : ℂ) • (Pz V z * adFun (cl[k]).K (fun x => (par.ψ (x / (cl[k]).g) : ℂ)) Y *
      Pz V z') = 0 := by
    by_cases hχ : (cl[k]).χ = 0
    · rw [hχ, Complex.ofReal_zero, zero_smul]
    rw [hcalc, hsand]
    by_cases hs : rs (pre cl k) z = rs (pre cl k) z'
    · obtain ⟨hg, hgap⟩ := h.gap k hk hχ
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hzz
      have hiB : i.1 ∈ (cl[k]).B := by
        have hi2 : i.1 ∈ pre cl k ∪ (cl[k]).B := hsucc ▸ i.2
        rw [mem_union] at hi2
        rcases hi2 with h1 | h1
        · exact absurd (congrFun hs ⟨i.1, h1⟩) hi
        · exact h1
      let u : Config L := fun j => if j ∈ (cl[k]).B then z j else z' j
      have hoff : ∀ j, j ∉ (cl[k]).B → u j = z' j := fun j hj => by simp [u, hj]
      have hne : u ≠ z' := by
        intro hu
        apply hi
        have := congrFun hu i.1
        simp only [u, hiB, ↓reduceIte] at this
        exact this
      have hdep : e k u = e k z := by
        refine h.dep k hk u z fun j hj => ?_
        by_cases hjB : j ∈ (cl[k]).B
        · simp [u, hjB]
        · have hjA : j ∈ pre cl k := by
            rw [hsucc, mem_union] at hj
            exact hj.resolve_right hjB
          simp only [u, hjB, ↓reduceIte]
          exact (congrFun hs ⟨j, hjA⟩).symm
      have hlt := hgap u z' hoff hne
      rw [hdep] at hlt
      have h1 : 1 ≤ |(e k z - e k z') / (cl[k]).g| := by
        rw [abs_div, le_div_iff₀ (abs_pos.mpr hg), one_mul]
        exact hlt.le
      show ((cl[k]).χ : ℂ) • (((par.ψ ((e k z - e k z') / (cl[k]).g) : ℝ) : ℂ) • _) = 0
      rw [par.ψ_vanish _ h1, Complex.ofReal_zero, zero_smul, smul_zero]
    · rw [hY z z' hs, smul_zero, smul_zero]
  -- the partial-trace part
  have hPB : ∀ σ : Cfg (pre cl k), Loc (cl[k]).Bᶜ (preProj V cl k σ) := fun σ =>
    (h.atom k hk.le σ).loc.mono (Finset.subset_compl_iff_disjoint_right.mpr hdis)
  have key2 : Pz V z * tau (cl[k]).B Y * Pz V z' = 0 := by
    have e1 := Pz_mul_preProj_self (cl := cl) hV z k
    have e2 := preProj_mul_Pz_self (cl := cl) hV z' k
    by_cases hs : rs (pre cl k) z = rs (pre cl k) z'
    · -- same prefix: compress on `A_k`, then the two prefix projectors of `A_{k+1}`
      have hA : Loc (pre cl k ∪ (pre cl (k + 1))ᶜ) (tau (cl[k]).B Y) := by
        refine (tau_loc _ Y).mono fun j hj => ?_
        by_cases hjA : j ∈ pre cl k
        · exact mem_union_left _ hjA
        · refine mem_union_right _ (Finset.mem_compl.mpr ?_)
          rw [hsucc, mem_union]
          rintro (h1 | h1)
          · exact hjA h1
          · exact (Finset.mem_compl.mp hj) h1
      obtain ⟨a, ha, hFa, -⟩ := (h.atom k hk.le (rs (pre cl k) z)).compress hA
        (disjoint_compl_right_iff.mpr (pre_sub_succ cl k))
      have hca : ∀ σ : Cfg (pre cl (k + 1)), Commute (preProj V cl (k + 1) σ) a := fun σ =>
        (h.atom (k + 1) hk σ).loc.commute ha disjoint_compl_right
      have f1 := Pz_mul_preProj_self (cl := cl) hV z (k + 1)
      have f2 := preProj_mul_Pz_self (cl := cl) hV z' (k + 1)
      rw [← hs] at e2
      calc Pz V z * tau (cl[k]).B Y * Pz V z'
          = Pz V z * (preProj V cl k (rs (pre cl k) z) * tau (cl[k]).B Y *
              preProj V cl k (rs (pre cl k) z)) * Pz V z' := by
            conv_lhs => rw [← e1, ← e2]
            simp only [mul_assoc]
        _ = Pz V z * a * Pz V z' := by
            rw [hFa, ← mul_assoc (Pz V z), e1]
        _ = Pz V z * (preProj V cl (k + 1) (rs (pre cl (k + 1)) z) * a) *
              (preProj V cl (k + 1) (rs (pre cl (k + 1)) z') * Pz V z') := by
            rw [f2, ← mul_assoc, f1]
        _ = Pz V z * a * (preProj V cl (k + 1) (rs (pre cl (k + 1)) z) *
              preProj V cl (k + 1) (rs (pre cl (k + 1)) z')) * Pz V z' := by
            rw [(hca _).eq]
            simp only [mul_assoc]
        _ = 0 := by rw [preProj_orth hV (k + 1) hzz, mul_zero, zero_mul]
    · calc Pz V z * tau (cl[k]).B Y * Pz V z'
          = Pz V z * (preProj V cl k (rs (pre cl k) z) * tau (cl[k]).B Y *
              preProj V cl k (rs (pre cl k) z')) * Pz V z' := by
            conv_lhs => rw [← e1, ← e2]
            simp only [mul_assoc]
        _ = Pz V z * tau (cl[k]).B (preProj V cl k (rs (pre cl k) z) * Y *
              preProj V cl k (rs (pre cl k) z')) * Pz V z' := by
            rw [tau_mul_right (hPB _), tau_mul_left (hPB _)]
        _ = 0 := by rw [hY.preProj hs, tau_zero', mul_zero, zero_mul]
  unfold Tcore
  calc Pz V z * (((cl[k]).χ : ℂ) • adFun (cl[k]).K (fun x => (par.ψ (x / (cl[k]).g) : ℂ)) Y +
        ((1 - (cl[k]).χ : ℝ) : ℂ) • tau (cl[k]).B Y) * Pz V z'
      = ((cl[k]).χ : ℂ) • (Pz V z * adFun (cl[k]).K (fun x => (par.ψ (x / (cl[k]).g) : ℂ)) Y *
          Pz V z') + ((1 - (cl[k]).χ : ℝ) : ℂ) • (Pz V z * tau (cl[k]).B Y * Pz V z') := by
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    _ = 0 := by rw [key1, key2, smul_zero, add_zero]

theorem Tlist_append (par : I1FRun.Params) (l1 l2 : List (I1FRun.Core L)) (W : Op L) :
    Tlist par (l1 ++ l2) W = Tlist par l2 (Tlist par l1 W) := by
  induction l1 generalizing W with
  | nil => rfl
  | cons P Ps ih => exact ih _

theorem blk_take (par : I1FRun.Params) (h : FrameRes V cl e) (Φ : Op L) :
    ∀ k, k ≤ cl.length → BlkInv V cl k (Tlist par (cl.take k) (I1FTens.pinch (freeL cl) Φ)) := by
  intro k
  induction k with
  | zero => intro _; exact blk_zero h Φ
  | succ k ih =>
    intro hk
    have hk' : k < cl.length := hk
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, Tlist_append]
    exact blk_step par h hk' (ih hk'.le)

theorem blk_TmapL (par : I1FRun.Params) (h : FrameRes V cl e) (Φ : Op L) :
    BlkInv V cl cl.length (TmapL par cl Φ) := by
  have := blk_take par h Φ cl.length le_rfl
  rwa [List.take_length] at this

theorem blk_end {Y : Op L} (hY : BlkInv V cl cl.length Y) {z z' : Config L} (hne : z ≠ z') :
    Pz V z * Y * Pz V z' = 0 := by
  refine hY z z' fun hs => hne ?_
  funext j
  exact congrFun hs ⟨j, mem_pre_length cl j⟩

theorem conj_back (hV : V ∈ unitaryGroup (Config L) ℂ) (Y : Op L) (z z' : Config L) :
    I1VFrame.wproj z * (V * Y * star V) * I1VFrame.wproj z' = V * (Pz V z * Y * Pz V z') * star V := by
  unfold Pz
  calc I1VFrame.wproj z * (V * Y * star V) * I1VFrame.wproj z'
      = (V * star V) * I1VFrame.wproj z * (V * Y * star V) * I1VFrame.wproj z' * (V * star V) := by
        rw [Vs hV, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- **Item L1** (statement copy of `DTList.tmapL_diag`). -/
theorem tmapL_diag_L1 {par : I1FRun.Params} {V : Op L} {cl : List (I1FRun.Core L)}
    {e : ℕ → Config L → ℝ} (h : FrameRes V cl e) (M : Op L) :
    (V * TmapL par cl (star V * M * V) * star V).IsDiag := by
  intro z z' hne
  have h0 := blk_end (blk_TmapL par h (star V * M * V)) hne
  have h1 := conj_back h.unit (TmapL par cl (star V * M * V)) z z'
  rw [h0, mul_zero, zero_mul] at h1
  have h2 := congrFun (congrFun h1 z) z'
  rw [wproj_entry] at h2
  exact h2

end Res

end PX.DT
