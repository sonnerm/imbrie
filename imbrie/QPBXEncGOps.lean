import imbrie.QPBXEncG
import imbrie.QPBXEncFPort
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowWO
import imbrie.QPBXLabEnc
import imbrie.QPBXFlowOps
import imbrie.QPBXLabCO
import imbrie.QPBXEncF

/-! # QPBXEncGOps · OPS-CF2: the operation count of the rule-2 code `toTermF2`

Round of 2026-12-08; log `QP_ENCG_log.md`. No existing file is edited.

The induction of `QPBXEncFOps.lenL_flF_le`, on `flF2` directly (no guide hypothesis is needed),
with the `conj` count of rule 2: a `conj T` node with reach `R = img S ∪ usubF a` emits at most
`(grp (ndS T) (A2 T R)).card` ports per side, the number of runs of `ndS T` meeting `R`
(`conjPorts2`), whatever the guide and whatever the rest of the term.

* `lenL_flF2_le`, `opsCF2` (OPS-CF2): `ops ≤ 4 + 3 opsB + 8 portF2`.
* `portF2_le_cpF2`: `4 · portF2 ≤ opsB + 4 + 4 · cpF2` (leaves and word ports paid by OPS, as
  `QPBXEncFPort.portF_le_cpF`); `cpF2_le_sites`: `cpF2 ≤ 2 Σ_conj |R ∩ ndS T|` (the node's OWN
  reach, not the global `U`).
* `cpF2_cexP`: on the obstruction family `QPBXEncFPort.cexP` of rule 1 the rule-2 `conj` count is
  `0` (each `conj` node has an empty reach), against `portF ≥ 2 m²` for rule 1. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXFlow QPBXLab QPBXFlowOps QPBXLabCO QPBXEncF QPBXEncG

namespace QPBXEncGOps

variable {L : ℕ}

/-! ## 1. The guide-free counts of rule 2 -/

/-- **The ports of a `conj` node under rule 2**, both sides: two per run of `ndS T` meeting the
node's reach `R`. -/
def conjPorts2 (R : Finset ℤ) : UKind L → ℕ
  | .conj T => 2 * (grp (ndS T) (A2 T R)).card
  | _ => 0

/-- **Extra ports per pass of `toTermF2`**: one per opaque leaf, the rule-2 `conj` ports, and
`3 m + 1` per word. -/
def portF2 : LEx L → ℕ
  | .opq _ => 1
  | .un k S _ _ a => conjPorts2 (img S ∪ usubF a) k + portF2 a
  | .word _ _ _ _ a0 m _ _ _ as => 3 * m + 1 + portF2 a0 + ∑ k : Fin m, portF2 (as k)

/-- **The `conj` part of `portF2`.** -/
def cpF2 : LEx L → ℕ
  | .opq _ => 0
  | .un k S _ _ a => conjPorts2 (img S ∪ usubF a) k + cpF2 a
  | .word _ _ _ _ a0 _ _ _ _ as => cpF2 a0 + ∑ k, cpF2 (as k)

/-- The reach sites a `conj` node can change. -/
def conjSites2 (R : Finset ℤ) : UKind L → ℕ
  | .conj T => (R ∩ ndS T).card
  | _ => 0

/-- **`Σ_conj |R_node ∩ ndS T|`** (rule 2's site count: each node sees only its own reach). -/
def cjS2 : LEx L → ℕ
  | .opq _ => 0
  | .un k S _ _ a => conjSites2 (img S ∪ usubF a) k + cjS2 a
  | .word _ _ _ _ a0 _ _ _ _ as => cjS2 a0 + ∑ k, cjS2 (as k)

theorem A2_empty (T : Op L) : A2 T ∅ = ∅ := by
  unfold A2; simp

/-- **The runs of `ndS T` meeting `R` are at most the sites of `R` in `ndS T`.** -/
theorem card_grp_A2_le (T : Op L) (R : Finset ℤ) :
    (grp (ndS T) (A2 T R)).card ≤ (R ∩ ndS T).card := by
  have hsub : grp (ndS T) (A2 T R) ⊆
      (R ∩ ndS T).image fun y => (A2 T R).filter fun x => sameRun (ndS T) x y := by
    intro G hG
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hxA, y, hyR, hxy⟩ := Finset.mem_filter.1 hx
    have hyA : y ∈ ndS T := hxy y (min_le_right x y) (le_max_right x y)
    refine Finset.mem_image.2 ⟨y, Finset.mem_inter.2 ⟨hyR, hyA⟩, ?_⟩
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hwy⟩
      exact ⟨hw, QPBXEncFRec.sameRun_trans hxy (QPBXEncFRec.sameRun_symm hwy)⟩
    · rintro ⟨hw, hxw⟩
      exact ⟨hw, QPBXEncFRec.sameRun_trans (QPBXEncFRec.sameRun_symm hxw) hxy⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem conjPorts2_le (R : Finset ℤ) : ∀ k : UKind L, conjPorts2 R k ≤ 2 * conjSites2 R k
  | .conj T => by
      simp only [conjPorts2, conjSites2]
      exact Nat.mul_le_mul_left 2 (card_grp_A2_le T R)
  | .pinch => le_refl _
  | .offd => le_refl _
  | .note _ => le_refl _
  | .shell _ _ _ _ _ => le_refl _

/-- **`cpF2 ≤ 2 · Σ_conj |R_node ∩ ndS T|`.** -/
theorem cpF2_le_sites : ∀ τ : LEx L, cpF2 τ ≤ 2 * cjS2 τ
  | .opq _ => by simp [cpF2, cjS2]
  | .un k S _ _ a => by
      have h1 := conjPorts2_le (img S ∪ usubF a) k
      have h2 := cpF2_le_sites a
      simp only [cpF2, cjS2]
      omega
  | .word _ _ _ _ a0 m _ _ _ as => by
      have h0 := cpF2_le_sites a0
      have hk : ∑ k : Fin m, cpF2 (as k) ≤ ∑ k : Fin m, 2 * cjS2 (as k) :=
        Finset.sum_le_sum fun k _ => cpF2_le_sites (as k)
      simp only [cpF2, cjS2]
      rw [Nat.mul_add, Finset.mul_sum]
      omega

/-- **The leaves and the word ports are paid by OPS**: `4 · portF2 ≤ opsB + 4 + 4 · cpF2`. -/
theorem portF2_le_cpF2 : ∀ τ : LEx L, 4 * portF2 τ ≤ QPBXFlow.opsB τ + 4 + 4 * cpF2 τ
  | .opq _ => by simp [portF2, cpF2, QPBXFlow.opsB]
  | .un k _ _ _ a => by
      have := portF2_le_cpF2 a
      simp only [portF2, cpF2, QPBXFlow.opsB]
      omega
  | .word _ _ _ _ a0 m _ _ _ as => by
      have h0 := portF2_le_cpF2 a0
      have hk : ∑ k : Fin m, 4 * portF2 (as k) ≤
          ∑ k : Fin m, (QPBXFlow.opsB (as k) + 4 + 4 * cpF2 (as k)) :=
        Finset.sum_le_sum fun k _ => portF2_le_cpF2 (as k)
      simp only [portF2, cpF2, QPBXFlow.opsB]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hk
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega

/-! ## 2. The invariant (OPS-CF2) -/

theorem lenL_flF2_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      lenL (flF2 plusAt val keep U g τ pos c r).1 + lenL (flF2 plusAt val keep U g τ pos c r).2.1 ≤
        3 * opsB τ + 8 * portF2 τ
  | .opq _, pos, c, r => by
      simp [flF2, lenL_cons, lenL_nil, len_portOf, opsB, portF2]
  | .un k S z z' a, pos, c, r => by
      rw [flF2, opsB, portF2]
      have hs : ∀ r0, lenL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF2 plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).1 +
          lenL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF2 plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).2.1 ≤
          32 + rowsMax k + (3 * opsB a + 8 * portF2 a) := fun r0 =>
        QPBXEncFOps.lenL_slotF_le _ c r0 _ _ _ _ _ (rowsMax k) (3 * opsB a + 8 * portF2 a)
          (fun c' => nodeRows_len plusAt val keep k z z' c')
          (fun c' r' => lenL_flF2_le plusAt val keep U g a _ c' r')
      cases k with
      | conj T =>
          unfold unF2 conjF2
          simp only
          have h1 := hs (flipSet r (g.chI pos ∩ (U ∩ A2 T (img S ∪ usubF a))))
          have c1 := QPBXEncFOps.card_grp_le (ndS T) (g.chI pos ∩ (U ∩ A2 T (img S ∪ usubF a)))
            (A2 T (img S ∪ usubF a))
            (Finset.inter_subset_right.trans Finset.inter_subset_right)
          have c2 := QPBXEncFOps.card_grp_le (ndS T) (g.chO pos ∩ (U ∩ A2 T (img S ∪ usubF a)))
            (A2 T (img S ∪ usubF a))
            (Finset.inter_subset_right.trans Finset.inter_subset_right)
          rw [lenL_append, lenL_append, lenL_append, lenL_append, QPBXEncFOps.lenL_portsG,
            QPBXEncFOps.lenL_portsG] at *
          simp only [conjPorts2, rowsMax] at *
          omega
      | _ =>
          have := hs r
          simp only [unF2, conjPorts2, rowsMax] at *
          omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF2, opsB, portF2]
      simp only
      rw [lenL_append, lenL_append]
      have hh : lenL (hdrF g pos m) = 4 * m := by
        unfold hdrF
        have : ∀ l : List Flow, (∀ f ∈ l, lenL [f] = 4) → lenL l = 4 * l.length := by
          intro l
          induction l with
          | nil => intro _; simp [lenL_nil]
          | cons f fs ih =>
              intro hl
              have h1 := hl f List.mem_cons_self
              have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
              rw [show f :: fs = [f] ++ fs from rfl, lenL_append, h1, h2]
              simp; ring
        rw [this _ (by
          intro f hf
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
          split_ifs <;> simp [lenL_cons, lenL_nil, mkA, mkB, len_port]), List.length_ofFn]
      have hsp := QPBXEncFOps.lenL_spine_perm
        (fun j => Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0))
            (fun c'' r'' => flF2 plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            ((g.chI (pos ++ [k.val + 1]) \ dropN U (as k)) ∩ (img (S k) ∪ usubF (as k))) c' r'
            (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF2 plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
          j)
        (fun j => Fin.cases (32 + 0 + (3 * opsB a0 + 8 * portF2 a0))
          (fun k => 48 + (3 * opsB (as k) + 8 * portF2 (as k))) j)
        (by
          intro j c' r'
          refine Fin.cases ?_ (fun k => ?_) j
          · simp only [Fin.cases_zero]
            exact QPBXEncFOps.lenL_slotF_le _ _ _ _ _ _ _ _ 0 _ (fun _ => by simp)
              fun c'' r'' => lenL_flF2_le plusAt val keep U g a0 _ c'' r''
          · simp only [Fin.cases_succ]
            exact QPBXEncFOps.lenL_collF_le _ _ _ _ _ _ _ _ _
              fun c'' r'' => lenL_flF2_le plusAt val keep U g (as k) _ c'' r'')
        (fun j =>
          Fin.cases
            (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
            (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
              else (QPBXW3.anch (as k)).getD c) j)
        (topoF
          (fun j j' => decide (j ≠ j') &&
            decide ((Fin.cases (img S0 ∪ reachF U a0) (fun k => img (S k) ∪ reachF U (as k)) j :
                Finset ℤ) ∩ Fin.cases (img S0 ∪ reachF U a0)
                (fun k => img (S k) ∪ reachF U (as k)) j').Nonempty &&
            pbF (fun i => g.side (pos ++ [i])) j.val j'.val)
          (fun j =>
            Fin.cases
              (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
              (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
                else (QPBXW3.anch (as k)).getD c) j))
        (QPBXEncFOps.topoF_perm _ _) c r
      rw [Fin.sum_univ_succ] at hsp
      simp only [Fin.cases_zero, Fin.cases_succ] at hsp
      have e1 : ∑ k : Fin m, (8 + (48 + (3 * opsB (as k) + 8 * portF2 (as k)))) =
          56 * m + 3 * ∑ k : Fin m, opsB (as k) + 8 * ∑ k : Fin m, portF2 (as k) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
        ring
      have e2 : ∑ k : Fin m, (16 + opsB (as k)) = 16 * m + ∑ k : Fin m, opsB (as k) := by
        simp [Finset.sum_add_distrib]
        ring
      omega

/-- **OPS-CF2** (frozen form). -/
def OpsCF2Stmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      (QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).length ≤
        4 + 3 * QPBXFlow.opsB τ + 8 * portF2 τ

/-- **OPS-CF2 (proved).** -/
theorem opsCF2 : OpsCF2Stmt := by
  intro L plusAt val keep q piv τ
  have h := lenL_flF2_le plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q fun _ => false
  have h' : (QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).length =
      4 + (lenL (flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).1 +
        lenL (revL (flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q
          fun _ => false).2.1)) + 0 := by
    show (QPT2Code.compile (.node 0 .word
      ((flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).1 ++
        revL (flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q
          fun _ => false).2.1) [])).length = _
    rw [len_node_word, lenL_append]
    simp
  rw [h', lenL_revL]
  omega

/-! ## 3. The rule-1 obstruction is gone -/

/-- **On `cexP` (rule 1: `portF ≥ 2 m²`) rule 2 emits no `conj` port**: every `conj` node of
`cexP m` has an empty reach (its slot is unlabelled and its child is opaque). -/
theorem cpF2_cexP (m : ℕ) : cpF2 (QPBXEncFPort.cexP m) = 0 := by
  unfold QPBXEncFPort.cexP
  simp [cpF2, conjPorts2, usubF, img, A2_empty, grp]

end QPBXEncGOps
