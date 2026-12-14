import imbrie.QPBXEncFAsm
import imbrie.QPBXLabCO
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowWO
import imbrie.QPBXLabEnc
import imbrie.QPBXFlowOps

/-! # QPBXEncFOps · OPS-CF: the operation count of the charge-flow code `toTermF`

Structural induction over `flF`, as `QPBXLabCO.opsCO` for `flO`. Invariant (per labeled term,
position, cursor and running label; any guide and any tracked set `U`):
`len(pass 1) + len(pass 2) ≤ 3 · opsB τ + 8 · portF U τ`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXFlow QPBXLab QPBXFlowOps QPBXLabCO QPBXEncF

namespace QPBXEncFOps

variable {L : ℕ}

/-! ## Ports -/

theorem lenL_map_portOf (c : ℤ) : ∀ l : List (Finset ℤ), lenL (l.map (portOf c)) = 4 * l.length
  | [] => by simp [lenL_nil]
  | x :: xs => by
      rw [List.map_cons, lenL_cons, len_portOf, lenL_map_portOf c xs, List.length_cons]
      ring

theorem lenL_portsG (c : ℤ) (A ch : Finset ℤ) : lenL (portsG c A ch) = 4 * (grp A ch).card := by
  rw [portsG, lenL_map_portOf, Finset.length_toList]

/-- Fewer charged sites, fewer groups. -/
theorem card_grp_le (A a B : Finset ℤ) (h : a ⊆ B) : (grp A a).card ≤ (grp A B).card := by
  have e : grp A a = (a.image fun x => B.filter (sameRun A x)).image
      fun G => G.filter (· ∈ a) := by
    rw [grp, Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    ext y
    simp only [Finset.mem_filter, Function.comp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h h1, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  rw [e]
  refine (Finset.card_image_le).trans ?_
  refine Finset.card_le_card ?_
  rw [grp]
  exact Finset.image_subset_image h

/-! ## Slots -/

theorem lenL_slotF_le (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (R B : ℕ) (hR : ∀ c, (rows c).length ≤ R)
    (hB : ∀ c r, lenL (inner c r).1 + lenL (inner c r).2.1 ≤ B) :
    lenL (slotF o c r W T T' inner rows).1 + lenL (slotF o c r W T T' inner rows).2.1 ≤
      32 + R + B := by
  unfold slotF
  simp only
  have h4 := hR (if h : W.Nonempty then W.min' h else c)
  have h3 := hB (if h : W.Nonempty then W.min' h else c)
    (flipSet r (chargeOf r W (if o then T' else T)))
  have hm := lenL_mk o
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at *
    simp only [lenL_cons, lenL_nil, len_node_word, lenL_append, len_portOf, List.length_nil] at *
    omega
  · simp only [↓reduceIte] at *
    simp only [lenL_cons, lenL_nil, len_node_word, lenL_append, len_portOf, List.length_nil,
      mkO, len_port, List.length_nil] at *
    omega

theorem lenL_collF_le (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (B : ℕ)
    (hB : ∀ c r, lenL (inner c r).1 + lenL (inner c r).2.1 ≤ B) :
    lenL (collF o j c r W T T' inner).1 + lenL (collF o j c r W T T' inner).2.1 ≤ 48 + B := by
  unfold collF
  simp only
  have := lenL_slotF_le o c (flipSet r j) W T T' inner (fun _ => []) 0 B (fun _ => by simp) hB
  rw [lenL_append, lenL_append, lenL_append, lenL_append]
  simp only [lenL_cons, lenL_nil, len_portOf]
  omega

/-! ## The visiting order is a permutation -/

theorem pickMin_mem {k : ℕ} (a : Fin k → ℤ) :
    ∀ (l : List (Fin k)) (y : Fin k), pickMin a l = some y → y ∈ l
  | [], y, h => by simp [pickMin] at h
  | x :: xs, y, h => by
      simp only [pickMin] at h
      rcases hp : pickMin a xs with _ | z
      · rw [hp] at h
        simp only [Option.some.injEq] at h
        subst h; exact List.mem_cons_self
      · rw [hp] at h
        have hz := pickMin_mem a xs z hp
        by_cases hc : a z < a x
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h; exact List.mem_cons_of_mem _ hz
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h; exact List.mem_cons_self

theorem topoAux_perm {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) :
    ∀ (f : ℕ) (rest : List (Fin k)), rest.length ≤ f → (topoAux e a f rest).Perm rest
  | 0, rest, _ => by simp [topoAux]
  | f + 1, rest, hl => by
      simp only [topoAux]
      generalize hp : pickMin a (if (rest.filter fun j => rest.all fun j' => !e j' j) = [] then rest
        else rest.filter fun j => rest.all fun j' => !e j' j) = o
      cases o with
      | none => exact List.Perm.refl _
      | some j =>
          have hj := pickMin_mem a _ j hp
          have hjr : j ∈ rest := by
            split_ifs at hj with hh
            · exact hj
            · exact (List.mem_filter.1 hj).1
          have hlen : (rest.erase j).length ≤ f := by
            rw [List.length_erase_of_mem hjr]; omega
          exact (List.Perm.cons j (topoAux_perm e a f _ hlen)).trans (List.perm_cons_erase hjr).symm

theorem topoF_perm {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) :
    (topoF e a).Perm (List.finRange k) :=
  topoAux_perm e a k _ (by simp)

theorem lenL_spine_perm {n : ℕ}
    (g : Fin n → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (B : Fin n → ℕ)
    (hB : ∀ k c r, lenL (g k c r).1 + lenL (g k c r).2.1 ≤ B k) (a : Fin n → ℤ)
    (ord : List (Fin n)) (h : ord.Perm (List.finRange n)) (p : ℤ) (r : ℤ → Bool) :
    lenL (spineO g a ord p r).1 + lenL (spineO g a ord p r).2.1 ≤ ∑ k : Fin n, (8 + B k) := by
  refine (lenL_spineO_le g B hB a ord p r).trans ?_
  rw [(h.map _).sum_eq, ← Fin.sum_univ_def]

/-! ## The invariant -/

theorem lenL_flF_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      lenL (flF plusAt val keep U g τ pos c r).1 + lenL (flF plusAt val keep U g τ pos c r).2.1 ≤
        3 * opsB τ + 8 * portF U τ
  | .opq _, pos, c, r => by
      simp [flF, lenL_cons, lenL_nil, len_portOf, opsB, portF]
  | .un k S z z' a, pos, c, r => by
      rw [flF, opsB, portF]
      have hs : ∀ r0, lenL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).1 +
          lenL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).2.1 ≤
          32 + rowsMax k + (3 * opsB a + 8 * portF U a) := fun r0 =>
        lenL_slotF_le _ c r0 _ _ _ _ _ (rowsMax k) (3 * opsB a + 8 * portF U a)
          (fun c' => nodeRows_len plusAt val keep k z z' c')
          (fun c' r' => lenL_flF_le plusAt val keep U g a _ c' r')
      cases k with
      | conj T =>
          unfold unF conjF
          simp only
          have h1 := hs (flipSet r (g.chI pos ∩ (U ∩ ndS T)))
          have c1 := card_grp_le (ndS T) (g.chI pos ∩ (U ∩ ndS T)) (U ∩ ndS T)
            Finset.inter_subset_right
          have c2 := card_grp_le (ndS T) (g.chO pos ∩ (U ∩ ndS T)) (U ∩ ndS T)
            Finset.inter_subset_right
          rw [lenL_append, lenL_append, lenL_append, lenL_append, lenL_portsG, lenL_portsG] at *
          simp only [conjPorts, rowsMax] at *
          omega
      | _ =>
          have := hs r
          simp only [unF, conjPorts, rowsMax] at *
          omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF, opsB, portF]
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
      have hsp := lenL_spine_perm
        (fun j => Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0))
            (fun c'' r'' => flF plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
          j)
        (fun j => Fin.cases (32 + 0 + (3 * opsB a0 + 8 * portF U a0))
          (fun k => 48 + (3 * opsB (as k) + 8 * portF U (as k))) j)
        (by
          intro j c' r'
          refine Fin.cases ?_ (fun k => ?_) j
          · simp only [Fin.cases_zero]
            exact lenL_slotF_le _ _ _ _ _ _ _ _ 0 _ (fun _ => by simp)
              fun c'' r'' => lenL_flF_le plusAt val keep U g a0 _ c'' r''
          · simp only [Fin.cases_succ]
            exact lenL_collF_le _ _ _ _ _ _ _ _ _
              fun c'' r'' => lenL_flF_le plusAt val keep U g (as k) _ c'' r'')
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
        (topoF_perm _ _) c r
      rw [Fin.sum_univ_succ] at hsp
      simp only [Fin.cases_zero, Fin.cases_succ] at hsp
      have e1 : ∑ k : Fin m, (8 + (48 + (3 * opsB (as k) + 8 * portF U (as k)))) =
          56 * m + 3 * ∑ k : Fin m, opsB (as k) + 8 * ∑ k : Fin m, portF U (as k) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
        ring
      have e2 : ∑ k : Fin m, (16 + opsB (as k)) = 16 * m + ∑ k : Fin m, opsB (as k) := by
        simp [Finset.sum_add_distrib]
        ring
      omega

theorem opsCF : OpsCFStmt := by
  intro L plusAt val keep q piv τ
  have h := lenL_flF_le plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q fun _ => false
  have h' : (QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).length =
      4 + (lenL (flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q fun _ => false).1 +
        lenL (revL (flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q
          fun _ => false).2.1)) + 0 := by
    show (QPT2Code.compile (.node 0 .word
      ((flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q fun _ => false).1 ++
        revL (flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q
          fun _ => false).2.1) [])).length = _
    rw [len_node_word, lenL_append]
    simp
  rw [h', lenL_revL]
  omega

end QPBXEncFOps
