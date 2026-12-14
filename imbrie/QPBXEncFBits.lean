import imbrie.QPBXEncFAsm
import imbrie.QPBXLabCO
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowBits
import imbrie.QPBXEncF

/-! # QPBXEncFBits · BITS-CF: the numeric bits of `toTermF` are at most `2 bitsF + opsB`

Invariant (any guide `g`, position, cursor, running label): the bits of the two passes of `flF`
are at most `2 * bitsF U τ c + opsB τ`. Then `toTermF` (guide `gOpt`) is the specialisation. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXFlowBits

namespace QPBXEncFBits

open QPBXEncF hiding bitsF

/-! ## 1. Runs and groups -/

theorem sr_symm {A : Finset ℤ} {x y : ℤ} (h : sameRun A x y) : sameRun A y x := by
  intro w h1 h2
  exact h w (by rwa [min_comm]) (by rwa [max_comm])

theorem sr_trans {A : Finset ℤ} {x y z : ℤ} (h1 : sameRun A x y) (h2 : sameRun A y z) :
    sameRun A x z := by
  intro w hw1 hw2
  by_cases hA : min x y ≤ w ∧ w ≤ max x y
  · exact h1 w hA.1 hA.2
  · by_cases hB : min y z ≤ w ∧ w ≤ max y z
    · exact h2 w hB.1 hB.2
    · exfalso
      simp only [min_def, max_def] at hw1 hw2 hA hB
      split_ifs at hw1 hw2 hA hB <;> omega

theorem sr_self {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) : sameRun A x x := by
  intro w h1 h2
  have : w = x := by simp only [min_self, max_self] at h1 h2; omega
  rw [this]; exact hx

/-- The run of `x` in `A'` (inside `A`). -/
def runOf (A A' : Finset ℤ) (x : ℤ) : Finset ℤ := A'.filter (sameRun A x)

/-- The run containing a group. -/
def psi (A A' G : Finset ℤ) : Finset ℤ := A'.filter fun y => ∃ x ∈ G, sameRun A x y

theorem psi_eq {A A' ch : Finset ℤ} (hch : ch ⊆ A') (hA : A' ⊆ A) {x : ℤ} (hx : x ∈ ch) :
    psi A A' (ch.filter (sameRun A x)) = runOf A A' x := by
  ext y
  simp only [psi, runOf, Finset.mem_filter]
  constructor
  · rintro ⟨hy, x', ⟨hx', h1⟩, h2⟩
    exact ⟨hy, sr_trans h1 h2⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, x, ⟨hx, sr_self (hA (hch hx))⟩, h⟩

theorem bitsF_portOf_le_lb (c : ℤ) {ch W : Finset ℤ} (hs : ch ⊆ W) :
    bitsF (portOf c ch) ≤ lb c W := by
  by_cases hW : W.Nonempty
  · unfold lb
    simp only [hW, dite_true]
    exact bitsF_portOf_le c hs hW
  · have : ch = ∅ := by
      have : W = ∅ := Finset.not_nonempty_iff_eq_empty.1 hW
      subst this; exact Finset.subset_empty.1 hs
    subst this
    rw [portOf_empty_bits]; exact Nat.zero_le _

theorem bitsL_map_portOf (c : ℤ) :
    ∀ l : List (Finset ℤ), bitsL (l.map (portOf c)) = (l.map fun G => bitsF (portOf c G)).sum
  | [] => by simp [bitsL_nil]
  | x :: xs => by
      rw [List.map_cons, bitsL_cons, bitsL_map_portOf c xs, List.map_cons, List.sum_cons]

theorem bitsL_portsG_le (c : ℤ) {A A' ch : Finset ℤ} (hch : ch ⊆ A') (hA : A' ⊆ A) :
    bitsL (portsG c A ch) ≤ ∑ R ∈ grp A A', lb c R := by
  rw [portsG, bitsL_map_portOf, Finset.sum_map_toList]
  have h1 : ∀ G ∈ grp A ch, bitsF (portOf c G) ≤ lb c (psi A A' G) := by
    intro G hG
    apply bitsF_portOf_le_lb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hG
    intro y hy
    simp only [psi, Finset.mem_filter]
    have hy' := (Finset.mem_filter.1 hy)
    exact ⟨hch hy'.1, y, hy', sr_self (hA (hch hy'.1))⟩
  have h2 : ∑ G ∈ grp A ch, bitsF (portOf c G) ≤ ∑ G ∈ grp A ch, lb c (psi A A' G) :=
    Finset.sum_le_sum h1
  have hinj : Set.InjOn (psi A A') (grp A ch : Set (Finset ℤ)) := by
    intro G1 hG1 G2 hG2 h
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hG1)
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hG2)
    rw [psi_eq hch hA hx1, psi_eq hch hA hx2] at h
    have hm : x1 ∈ runOf A A' x2 := by
      rw [← h]; simp only [runOf, Finset.mem_filter]
      exact ⟨hch hx1, sr_self (hA (hch hx1))⟩
    simp only [runOf, Finset.mem_filter] at hm
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h1⟩
      exact ⟨hy, sr_trans hm.2 h1⟩
    · rintro ⟨hy, h1⟩
      exact ⟨hy, sr_trans (sr_symm hm.2) h1⟩
  have h3 : ∑ G ∈ grp A ch, lb c (psi A A' G) = ∑ R ∈ (grp A ch).image (psi A A'), lb c R :=
    (Finset.sum_image hinj).symm
  have h4 : (grp A ch).image (psi A A') ⊆ grp A A' := by
    intro R hR
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hG
    rw [psi_eq hch hA hx]
    exact Finset.mem_image.2 ⟨x, hch hx, rfl⟩
  have h5 := Finset.sum_le_sum_of_subset (f := fun R => lb c R) h4
  omega

/-! ## 2. One slot with a given orientation -/

section Slot

theorem bitsL_slotF_le (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (R I : ℤ → ℕ) (J : ℕ) (hR : ∀ c, rbits (rows c) ≤ R c)
    (hI : ∀ c r, bitsL (inner c r).1 + bitsL (inner c r).2.1 ≤ 2 * I c + J) :
    bitsL (slotF o c r W T T' inner rows).1 + bitsL (slotF o c r W T T' inner rows).2.1 ≤
      2 * QPBXFlow.slotB W R I c + J + 2 := by
  unfold slotF
  simp only
  have h4 := hR (QPBXLabCO.cp W c)
  have e : rbits ([] : List (ℕ × ℤ × ℕ)) = 0 := by simp [rbits]
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact QPBXLabCO.bitsL_slot_aux c W _ _ (QPBXFlow.chargeOf_sub _ _ _) (QPBXFlow.chargeOf_sub _ _ _) _ _ _ _ _ R I J
      (by simpa using QPBXLabCO.bitsL_mk false)
      (by
        change rbits (rows (QPBXLabCO.cp W c)) + rbits [] ≤ R (QPBXLabCO.cp W c)
        omega) (hI _ _)
  · simp only [↓reduceIte]
    exact QPBXLabCO.bitsL_slot_aux c W _ _ (QPBXFlow.chargeOf_sub _ _ _) (QPBXFlow.chargeOf_sub _ _ _) _ _ _ _ _ R I J
      (by simpa using QPBXLabCO.bitsL_mk true)
      (by
        change rbits [] + rbits (rows (QPBXLabCO.cp W c)) ≤ R (QPBXLabCO.cp W c)
        omega) (hI _ _)

end Slot

/-! ## 3. The visiting order is a permutation, and the spine -/

theorem pickMin_mem {k : ℕ} (a : Fin k → ℤ) : ∀ (l : List (Fin k)) (j : Fin k),
    pickMin a l = some j → j ∈ l
  | [], j, h => by simp [pickMin] at h
  | x :: xs, j, h => by
      simp only [pickMin] at h
      cases hp : pickMin a xs with
      | none =>
          rw [hp] at h
          simp only [Option.some.injEq] at h
          subst h; exact List.mem_cons_self
      | some y =>
          rw [hp] at h
          have hy := pickMin_mem a xs y hp
          simp only at h
          split_ifs at h with h1
          · simp only [Option.some.injEq] at h
            subst h; exact List.mem_cons_of_mem _ hy
          · simp only [Option.some.injEq] at h
            subst h; exact List.mem_cons_self

theorem topoAux_perm {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) :
    ∀ (f : ℕ) (rest : List (Fin k)), (topoAux e a f rest).Perm rest
  | 0, rest => by simp [topoAux]
  | f + 1, rest => by
      rw [topoAux]
      split
      · exact List.Perm.refl _
      · rename_i j hj
        have hmem : j ∈ rest := by
          have := pickMin_mem a _ j hj
          split_ifs at this
          · exact this
          · exact (List.mem_filter.1 this).1
        exact ((topoAux_perm e a f _).cons j).trans (List.perm_cons_erase hmem).symm

theorem topoF_perm {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) :
    (topoF e a).Perm (List.finRange k) := topoAux_perm e a k _

theorem hull_gap {H : Finset ℤ} {x y : ℤ} (hx : x ∈ H) (hy : y ∈ H) :
    (x - y).natAbs ≤ QPBXFlow.hullLen H := by
  have hne : H.Nonempty := ⟨x, hx⟩
  unfold QPBXFlow.hullLen
  simp only [hne, dite_true]
  have h1 := Finset.min'_le H x hx
  have h2 := Finset.min'_le H y hy
  have h3 := Finset.le_max' H x hx
  have h4 := Finset.le_max' H y hy
  omega

theorem gapsZ_le {m : ℕ} (a : Fin m → ℤ) (H : Finset ℤ) (hH : ∀ k, a k ∈ H) :
    ∀ (ord : List (Fin m)) (p : ℤ), p ∈ H →
      QPBXFlow.gapsZ p (ord.map a) ≤ ord.length * nbits (QPBXFlow.hullLen H)
  | [], p, _ => by simp [QPBXFlow.gapsZ]
  | k :: ks, p, hp => by
      simp only [List.map_cons, QPBXFlow.gapsZ, List.length_cons]
      have h1 := nbits_mono (hull_gap (hH k) hp)
      have h2 := gapsZ_le a H hH ks (a k) (hH k)
      rw [Nat.succ_mul]
      omega

theorem bits_spine_topo {n : ℕ}
    (g : Fin n → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (B : Fin n → ℕ) (a : Fin n → ℤ) (e : Fin n → Fin n → Bool) (H : Finset ℤ)
    (hH : ∀ k, a k ∈ H)
    (hB : ∀ k r, bitsL (g k (a k) r).1 + bitsL (g k (a k) r).2.1 ≤ B k)
    (p : ℤ) (hp : p ∈ H) (r : ℤ → Bool) :
    bitsL (QPBXLab.spineO g a (topoF e a) p r).1 + bitsL (QPBXLab.spineO g a (topoF e a) p r).2.1 ≤
      2 * (n * nbits (QPBXFlow.hullLen H)) + ∑ k, B k := by
  have h := QPBXLabCO.bitsL_spineO_le g B a hB (topoF e a) p r
  have hperm := topoF_perm e a
  have h1 := gapsZ_le a H hH (topoF e a) p hp
  have h2 : (topoF e a).length = n := by rw [hperm.length_eq, List.length_finRange]
  have h3 : ((topoF e a).map B).sum = ∑ k, B k := by
    rw [(hperm.map _).sum_eq, ← Fin.sum_univ_def]
  rw [h2] at h1
  omega

/-! ## 4. Unary nodes -/

section Un
variable {L : ℕ}

theorem bitsL_unF_le (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (X : ℕ)
    (hs : ∀ r, bitsL (slot r).1 + bitsL (slot r).2.1 ≤ X) :
    bitsL (unF k U chI chO c r slot).1 + bitsL (unF k U chI chO c r slot).2.1 ≤
      X + 2 * QPBXEncF.conjBits U k c := by
  cases k with
  | conj T =>
      unfold unF conjF
      simp only
      have ha := bitsL_portsG_le c (A := ndS T) (A' := U ∩ ndS T) (ch := chI ∩ (U ∩ ndS T))
        Finset.inter_subset_right Finset.inter_subset_right
      have hb := bitsL_portsG_le c (A := ndS T) (A' := U ∩ ndS T) (ch := chO ∩ (U ∩ ndS T))
        Finset.inter_subset_right Finset.inter_subset_right
      have hx := hs (flipSet r (chI ∩ (U ∩ ndS T)))
      simp only [QPBXEncF.conjBits]
      rw [bitsL_append, bitsL_append, bitsL_append, bitsL_append]
      omega
  | _ =>
      have := hs r
      simp only [unF, QPBXEncF.conjBits]
      omega

theorem bitsL_le_of_forall : ∀ l : List Flow, (∀ f ∈ l, bitsF f ≤ 2) → bitsL l ≤ 2 * l.length
  | [], _ => by simp [bitsL_nil]
  | f :: fs, h => by
      rw [bitsL_cons, List.length_cons]
      have h1 := h f List.mem_cons_self
      have h2 := bitsL_le_of_forall fs fun x hx => h x (List.mem_cons_of_mem _ hx)
      omega

theorem bitsL_hdrF_le (g : Gd) (pos : List ℕ) (m : ℕ) : bitsL (hdrF g pos m) ≤ 2 * m := by
  have := bitsL_le_of_forall (hdrF g pos m) (by
    intro f hf
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
    split_ifs
    · rw [mkB, bitsF_port]; exact nbits_le_of_lt_pow (by norm_num : (3 : ℕ) < 2 ^ 2)
    · rw [mkA, bitsF_port]; exact nbits_le_of_lt_pow (by norm_num : (2 : ℕ) < 2 ^ 2))
  simpa [hdrF] using this

theorem bits_flF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      bitsL (flF plusAt val keep U g τ pos c r).1 + bitsL (flF plusAt val keep U g τ pos c r).2.1 ≤
        2 * QPBXEncF.bitsF U τ c + QPBXFlow.opsB τ
  | .opq e, pos, c, r => by
      rw [flF, QPBXEncF.bitsF, QPBXFlow.opsB]
      have h := bitsF_portOf_le_lb c (ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e)))
        (W := U ∩ ndS (TEx.teval e)) Finset.inter_subset_right
      simp only [bitsL_cons, bitsL_nil]
      omega
  | .un k S z z' a, pos, c, r => by
      rw [flF, QPBXEncF.bitsF, QPBXFlow.opsB]
      have hs : ∀ r0, bitsL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).1 +
          bitsL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).2.1 ≤
          2 * QPBXFlow.slotB (img S) (fun c' => 3 * QPBXFlow.rowBits k c')
            (fun c' => QPBXEncF.bitsF U a c') c + QPBXFlow.opsB a + 2 := fun r0 =>
        bitsL_slotF_le (g.ori pos) c r0 (img S) _ _ _ _ (fun c' => 3 * QPBXFlow.rowBits k c')
          (fun c' => QPBXEncF.bitsF U a c') (QPBXFlow.opsB a)
          (fun c' => QPBXFlowBits.rbits_nodeRows_le plusAt val keep k z z' c')
          (fun c' r' => bits_flF plusAt val keep U g a _ c' r')
      have := bitsL_unF_le k U (g.chI pos) (g.chO pos) c r _ _ hs
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF, QPBXEncF.bitsF, QPBXFlow.opsB]
      simp only
      set a0' : ℤ := (if h : (img S0).Nonempty then (img S0).min' h
        else (QPBXW3.anch a0).getD c) with ha0'
      set a1 : Fin m → ℤ := fun k => (if h : (img (S k)).Nonempty then (img (S k)).min' h
        else (QPBXW3.anch (as k)).getD c) with ha1
      set H : Finset ℤ := insert c (Finset.univ.image fun j : Fin (m + 1) => Fin.cases a0' a1 j)
        with hH
      set fac : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
        Fin.cases
          (motive := fun _ => ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0))
            (fun c'' r'' => flF plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')) j
        with hfac
      set e : Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
        decide (j ≠ j') &&
          decide ((Fin.cases (motive := fun _ => Finset ℤ) (img S0 ∪ reachF U a0)
              (fun k => img (S k) ∪ reachF U (as k)) j ∩
            Fin.cases (motive := fun _ => Finset ℤ) (img S0 ∪ reachF U a0)
              (fun k => img (S k) ∪ reachF U (as k)) j').Nonempty) &&
          pbF (fun i => g.side (pos ++ [i])) j.val j'.val with he
      set B : Fin (m + 1) → ℕ := fun j =>
        Fin.cases (motive := fun _ => ℕ)
          (2 * QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => QPBXEncF.bitsF U a0 c') a0' +
            QPBXFlow.opsB a0 + 2)
          (fun k => 2 * (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => QPBXEncF.bitsF U (as k) c')
                (a1 k)) + QPBXFlow.opsB (as k) + 2) j with hB
      have hHmem : ∀ j, (Fin.cases a0' a1 j : ℤ) ∈ H := fun j =>
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hcH : c ∈ H := Finset.mem_insert_self _ _
      have hBj : ∀ (j : Fin (m + 1)) (r' : ℤ → Bool),
          bitsL (fac j (Fin.cases a0' a1 j) r').1 + bitsL (fac j (Fin.cases a0' a1 j) r').2.1 ≤
            B j := by
        intro j r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [hfac, hB, Fin.cases_zero]
          exact bitsL_slotF_le _ _ _ _ _ _ _ _ (fun _ => 0)
            (fun c' => QPBXEncF.bitsF U a0 c') (QPBXFlow.opsB a0) (fun _ => by simp [rbits])
            (fun c' r'' => bits_flF plusAt val keep U g a0 _ c' r'')
        · simp only [hfac, hB, Fin.cases_succ]
          unfold collF
          simp only
          have hs := bitsL_slotF_le (g.ori (pos ++ [k.val + 1])) (a1 k)
            (flipSet r' (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k)))) (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
            (fun _ => []) (fun _ => 0) (fun c' => QPBXEncF.bitsF U (as k) c')
            (QPBXFlow.opsB (as k)) (fun _ => by simp [rbits])
            (fun c'' r'' => bits_flF plusAt val keep U g (as k) _ c'' r'')
          have hj := bitsF_portOf_le_lb (a1 k)
            (ch := g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k)))
            (W := img (S k) ∪ usubF (as k)) Finset.inter_subset_right
          rw [bitsL_append, bitsL_append, bitsL_append, bitsL_append]
          simp only [bitsL_cons, bitsL_nil]
          omega
      have hsp := bits_spine_topo fac B (fun j => Fin.cases a0' a1 j) e H hHmem hBj c hcH r
      have hS1 : ∑ j, B j = (2 * QPBXFlow.slotB (img S0) (fun _ => 0)
            (fun c' => QPBXEncF.bitsF U a0 c') a0' + QPBXFlow.opsB a0 + 2) +
          ∑ k : Fin m, (2 * (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => QPBXEncF.bitsF U (as k) c')
                (a1 k)) + QPBXFlow.opsB (as k) + 2) := by
        rw [Fin.sum_univ_succ]
        simp [hB]
      have hS2 : ∑ k : Fin m, (2 * (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => QPBXEncF.bitsF U (as k) c')
                (a1 k)) + QPBXFlow.opsB (as k) + 2) ≤
          2 * ∑ k : Fin m, (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => QPBXEncF.bitsF U (as k) c')
                (a1 k)) + ∑ k : Fin m, (16 + QPBXFlow.opsB (as k)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => by omega
      have hh := bitsL_hdrF_le g pos m
      have key : bitsL (hdrF g pos m ++ (QPBXLab.spineO fac (fun j => Fin.cases a0' a1 j)
              (topoF e fun j => Fin.cases a0' a1 j) c r).1) +
          bitsL (hdrF g pos m ++ (QPBXLab.spineO fac (fun j => Fin.cases a0' a1 j)
              (topoF e fun j => Fin.cases a0' a1 j) c r).2.1) ≤
          2 * (2 * m + (m + 1) * nbits (QPBXFlow.hullLen H) +
            QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => QPBXEncF.bitsF U a0 c') a0' +
            ∑ k : Fin m, (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => QPBXEncF.bitsF U (as k) c')
                (a1 k))) + (12 + QPBXFlow.opsB a0 + ∑ k, (16 + QPBXFlow.opsB (as k))) := by
        rw [bitsL_append, bitsL_append]
        omega
      exact key

end Un

/-- **BITS-CF (proved)**: the numeric bits of `toTermF` are at most `2 bitsF + opsB`. -/
theorem bitsCF : QPBXEncF.BitsCFStmt := by
  intro L plusAt val keep q piv τ
  have h := bitsF_node_word 0 ((flF plusAt val keep (usubF τ)
        (gOpt plusAt val keep q τ) τ [] q fun _ => false).1 ++
      QPBXLab.revL (flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q
        fun _ => false).2.1) []
  have h' : ((QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).map fbits).sum =
      bitsL (flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q fun _ => false).1 +
        bitsL (flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q
          fun _ => false).2.1 := by
    have : ((QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).map fbits).sum =
        bitsF (.node 0 .word ((flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q
            fun _ => false).1 ++ QPBXLab.revL (flF plusAt val keep (usubF τ)
              (gOpt plusAt val keep q τ) τ [] q fun _ => false).2.1) []) := rfl
    rw [this, h, bitsL_append, QPBXLabCO.bitsL_revL]
    simp [rbits, nbits]
  rw [h']
  exact bits_flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q _

end QPBXEncFBits
