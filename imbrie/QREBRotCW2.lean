import imbrie.QREBAnc
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPCodexCellRule
import imbrie.QPCodexShellAddress

/-! # QREBRotCW2 (copy of QREBAncC, W2-C, with `chargeOf_congr` renamed): window, operations and bits of the restricted-contact encoder

New file only. Proves `CostEqStmt` and `BitsCEqStmt` of `QREBAnc.lean`, from `FlLocalStmt` (W2-A)
and `SpineReorderStmt` (W2-B), which are taken as hypotheses exactly as frozen.

One structural lemma (`inv_main`) for every additive measure `mu h` of a list of flows
(`h = wlen`, `h = 1`, `h = fbits`): along `flF3C` and `flF3`, both passes have the same measure
up to the anchor moves `ancS ν` (zero for `wlen` and `1`, `ancG` for `fbits`). -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPT2Cat QPT2Code QPBXT
open QPBXEncF QPCodex.CellRule QPCodex.ShellAddress

namespace QREBRotCW2
open QREBAnc

variable {L : ℕ}

/-! ## 1. Additive measures of flows -/

/-- The additive measure of a list of flows along an operation weight `h`. -/
def mu (h : QPT2Cat.Op → ℕ) (fs : List Flow) : ℕ := ((compileL fs).map h).sum

theorem compileL_append' (fs gs : List Flow) : compileL (fs ++ gs) = compileL fs ++ compileL gs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [compileL, ih]

theorem mu_nil (h : QPT2Cat.Op → ℕ) : mu h [] = 0 := by simp [mu, compileL]

theorem mu_append (h : QPT2Cat.Op → ℕ) (fs gs : List Flow) : mu h (fs ++ gs) = mu h fs + mu h gs := by
  simp [mu, compileL_append']

theorem mu_cons (h : QPT2Cat.Op → ℕ) (f : Flow) (fs : List Flow) :
    mu h (f :: fs) = mu h [f] + mu h fs := by
  rw [← List.singleton_append, mu_append]

theorem mu_node (h : QPT2Cat.Op → ℕ) (d : ℤ) (k : Kind) (kids : List Flow)
    (rows : List (ℕ × ℤ × ℕ)) :
    mu h [.node d k kids rows] = mu h kids + mu h [.node d k [] rows] := by
  simp only [mu, compileL, QPT2Code.compile, List.append_nil, List.map_append, List.sum_append]
  omega

mutual
theorem mu_revF (h : QPT2Cat.Op → ℕ) : ∀ f : Flow, mu h [QPBXLab.revF f] = mu h [f]
  | .port d q => rfl
  | .node d k kids rows => by
      rw [QPBXLab.revF, mu_node h d k (QPBXLab.revL kids), mu_node h d k kids, mu_revL h kids]
theorem mu_revL (h : QPT2Cat.Op → ℕ) : ∀ fs : List Flow, mu h (QPBXLab.revL fs) = mu h fs
  | [] => rfl
  | f :: fs => by
      rw [QPBXLab.revL, mu_append, mu_revF, mu_revL h fs, mu_cons h f fs]
      omega
end

/-! ## 2. The invariant, the spine, slots and colleagues -/

/-- Pass `b` of a result: `true` is pass 1, `false` is pass 2. -/
def pass (b : Bool) (x : List Flow × List Flow × (ℤ → Bool)) : List Flow :=
  if b then x.1 else x.2.1

/-- **The invariant**: both passes have the same measure up to the anchor moves `nO` (old order)
and `nC` (new order): `2 μ(x) + nO = 2 μ(y) + nC`. -/
def Inv (h : QPT2Cat.Op → ℕ) (x y : List Flow × List Flow × (ℤ → Bool)) (nO nC : ℕ) : Prop :=
  ∀ b, 2 * mu h (pass b x) + nO = 2 * mu h (pass b y) + nC

/-- The node costs along a spine (one pass). -/
def spineNu {k : ℕ} (μ : ℤ → ℕ) (a : Fin k → ℤ) : List (Fin k) → ℤ → ℕ
  | [], _ => 0
  | x :: xs, p => μ (a x - p) + spineNu μ a xs (a x)

theorem spineNu_add {k : ℕ} (c0 : ℕ) (ν μ : ℤ → ℕ) (hμ : ∀ d, μ d = c0 + ν d) (a : Fin k → ℤ) :
    ∀ (l : List (Fin k)) (p : ℤ), spineNu μ a l p = c0 * l.length + spineNu ν a l p
  | [], _ => by simp [spineNu]
  | x :: xs, p => by
      simp only [spineNu, hμ, spineNu_add c0 ν μ hμ a xs (a x), List.length_cons]
      ring

/-- **The measure of a spine**: the measures of its factor flows plus the node costs. -/
theorem mu_spineO {m : ℕ} (h : QPT2Cat.Op → ℕ)
    (fac : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (a : Fin m → ℤ) :
    ∀ (l : List (Fin m)) (p : ℤ) (r : ℤ → Bool) (b : Bool),
      mu h (pass b (QPBXLab.spineO fac a l p r)) =
        ((spineFac fac a l r).map fun t => mu h (if b then t.2.1 else t.2.2)).sum +
          spineNu (fun d => mu h [.node d .word [] []]) a l p
  | [], _, _, b => by cases b <;> simp [QPBXLab.spineO, spineFac, spineNu, pass, mu_nil]
  | k :: ks, p, r, b => by
      have ih := mu_spineO h fac a ks (a k) (fac k (a k) r).2.2 b
      cases b <;>
        simp only [QPBXLab.spineO, spineFac, spineNu, pass, ite_true, Bool.false_eq_true, ite_false,
          List.map_cons, List.sum_cons] at ih ⊢ <;>
        rw [mu_node, mu_append] <;> omega

theorem mu_slotNode (h : QPT2Cat.Op → ℕ) (p1 : Flow) (d : ℤ) (mk kids tl : List Flow)
    (rows : List (ℕ × ℤ × ℕ)) :
    mu h [p1, .node d .word (mk ++ kids ++ tl) rows] =
      mu h [p1] + mu h [.node d .word [] rows] + mu h mk + mu h kids + mu h tl := by
  rw [show [p1, Flow.node d .word (mk ++ kids ++ tl) rows] =
      [p1] ++ [Flow.node d .word (mk ++ kids ++ tl) rows] from rfl, mu_append, mu_node, mu_append,
    mu_append]
  omega

/-- **A slot preserves the invariant** (and the label), given it for the child at the entry. -/
theorem slotF_inv (h : QPT2Cat.Op → ℕ) (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (iC iO : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (rows : ℤ → List (ℕ × ℤ × ℕ)) (nO nC : ℕ)
    (hi : ∀ r', Inv h (iC (entry W c) r') (iO (entry W c) r') nO nC)
    (hl : ∀ r', (iC (entry W c) r').2.2 = (iO (entry W c) r').2.2) :
    Inv h (slotF o c r W T T' iC rows) (slotF o c r W T T' iO rows) nO nC ∧
      (slotF o c r W T T' iC rows).2.2 = (slotF o c r W T T' iO rows).2.2 := by
  have e : (if h : W.Nonempty then W.min' h else c) = entry W c := rfl
  simp only [slotF, e]
  generalize hch : chargeOf r W (if o then T' else T) = ch1
  have h1 := hi (flipSet r ch1)
  have h2 := hl (flipSet r ch1)
  generalize iC (entry W c) (flipSet r ch1) = kC at h1 h2 ⊢
  generalize iO (entry W c) (flipSet r ch1) = kO at h1 h2 ⊢
  rw [h2]
  refine ⟨fun b => ?_, rfl⟩
  have hb := h1 b
  cases b <;> simp only [pass, ite_true, Bool.false_eq_true, ite_false] at hb ⊢ <;>
    rw [mu_slotNode, mu_slotNode] <;> omega

/-- **A colleague preserves the invariant** (and the label). -/
theorem collF_inv (h : QPT2Cat.Op → ℕ) (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (W T T' : Finset ℤ)
    (iC iO : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (nO nC : ℕ)
    (hi : ∀ r', Inv h (iC (entry W c) r') (iO (entry W c) r') nO nC)
    (hl : ∀ r', (iC (entry W c) r').2.2 = (iO (entry W c) r').2.2) :
    Inv h (collF o j c r W T T' iC) (collF o j c r W T T' iO) nO nC ∧
      (collF o j c r W T T' iC).2.2 = (collF o j c r W T T' iO).2.2 := by
  obtain ⟨h1, h2⟩ := slotF_inv h o c (flipSet r j) W T T' iC iO (fun _ => []) nO nC hi hl
  simp only [collF]
  generalize slotF o c (flipSet r j) W T T' iC (fun _ => []) = xC at h1 h2 ⊢
  generalize slotF o c (flipSet r j) W T T' iO (fun _ => []) = xO at h1 h2 ⊢
  rw [h2]
  refine ⟨fun b => ?_, rfl⟩
  have hb := h1 b
  cases b <;> simp only [pass, ite_true, Bool.false_eq_true, ite_false, mu_append] at hb ⊢ <;>
    omega

/-- **The rule-3 rotation wrapper preserves the invariant** (and the label). -/
theorem unF3_inv (h : QPT2Cat.Op → ℕ) (k : UKind L) (N : Finset (Fin L)) (U R chI chO : Finset ℤ)
    (c : ℤ) (r : ℤ → Bool) (sC sO : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (nO nC : ℕ)
    (hi : ∀ r', Inv h (sC r') (sO r') nO nC) (hl : ∀ r', (sC r').2.2 = (sO r').2.2) :
    Inv h (unF3 k N U R chI chO c r sC) (unF3 k N U R chI chO c r sO) nO nC ∧
      (unF3 k N U R chI chO c r sC).2.2 = (unF3 k N U R chI chO c r sO).2.2 := by
  cases k with
  | conj T =>
      simp only [unF3]
      have h1 := hi (flipSet r (chI ∩ mask T N U R))
      have h2 := hl (flipSet r (chI ∩ mask T N U R))
      generalize sC (flipSet r (chI ∩ mask T N U R)) = xC at h1 h2 ⊢
      generalize sO (flipSet r (chI ∩ mask T N U R)) = xO at h1 h2 ⊢
      rw [h2]
      refine ⟨fun b => ?_, rfl⟩
      have hb := h1 b
      cases b <;> simp only [pass, ite_true, Bool.false_eq_true, ite_false, mu_append] at hb ⊢ <;>
        omega
  | _ => exact ⟨hi r, hl r⟩

/-! ## 3. Anchor moves for a general node cost -/

/-- `ancG` with the displacement cost `ν` in place of `nbits ∘ natAbs`. -/
def ancS (ν : ℤ → ℕ) (rf : List ℕ → LEx L → Finset ℤ) (sd : List ℕ → Bool) :
    LEx L → List ℕ → ℤ → ℕ
  | .opq _, _, _ => 0
  | .un _ S _ _ a, pos, c => ancS ν rf sd a (pos ++ [0]) (entry (img S) c)
  | .word _ S0 _ _ a0 m S _ _ as, pos, c =>
      2 * spineNu ν (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => sd (pos ++ [i]))
            (fun j => Fin.cases (img S0 ∪ rf (pos ++ [0]) a0)
              (fun k => img (S k) ∪ rf (pos ++ [k.val + 1]) (as k)) j))
            (QPBXEncFInj.ancW c S0 a0 S as)) c +
        ancS ν rf sd a0 (pos ++ [0]) (entry (img S0) (QPBXEncFInj.ancW c S0 a0 S as 0)) +
        ∑ k : Fin m, ancS ν rf sd (as k) (pos ++ [k.val + 1])
          (entry (img (S k)) (QPBXEncFInj.ancW c S0 a0 S as k.succ))

theorem spineNu_bits {k : ℕ} (a : Fin k → ℤ) :
    ∀ (l : List (Fin k)) (p : ℤ), spineNu (fun d => nbits d.natAbs) a l p = spineDisp a l p
  | [], _ => rfl
  | x :: xs, p => by simp only [spineNu, spineDisp, spineNu_bits a xs (a x)]

theorem ancS_bits (rf : List ℕ → LEx L → Finset ℤ) (sd : List ℕ → Bool) :
    ∀ (a : LEx L) (pos : List ℕ) (c : ℤ),
      ancS (fun d => nbits d.natAbs) rf sd a pos c = ancG rf sd a pos c
  | .opq _, _, _ => by simp [ancS, ancG]
  | .un _ S _ _ a, pos, c => by
      simp only [ancS, ancG]; exact ancS_bits rf sd a _ _
  | .word _ S0 _ _ a0 m S _ _ as, pos, c => by
      simp only [ancS, ancG, spineNu_bits, ancS_bits rf sd a0, ancS_bits rf sd (as _)]

theorem ancS_zero (rf : List ℕ → LEx L → Finset ℤ) (sd : List ℕ → Bool) :
    ∀ (a : LEx L) (pos : List ℕ) (c : ℤ), ancS (fun _ => 0) rf sd a pos c = 0
  | .opq _, _, _ => by simp [ancS]
  | .un _ S _ _ a, pos, c => by
      simp only [ancS]; exact ancS_zero rf sd a _ _
  | .word _ S0 _ _ a0 m S _ _ as, pos, c => by
      have : ∀ {k : ℕ} (a : Fin k → ℤ) (l : List (Fin k)) (p : ℤ), spineNu (fun _ => 0) a l p = 0 := by
        intro k a l
        induction l with
        | nil => intro p; rfl
        | cons x xs ih => intro p; simp [spineNu, ih]
      simp only [ancS, this, ancS_zero rf sd a0, ancS_zero rf sd (as _)]
      simp

/-! ## 4. Locality of slots and colleagues -/

/-- One factor is local for `R` (the body of `FacLocal` for a single function). -/
def LocF (f : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (R : Finset ℤ) : Prop :=
  (∀ c r r', (∀ x ∈ R, r x = r' x) →
    (f c r).1 = (f c r').1 ∧ (f c r).2.1 = (f c r').2.1 ∧
      ∀ x, xor ((f c r).2.2 x) (r x) = xor ((f c r').2.2 x) (r' x)) ∧
  (∀ c r x, x ∉ R → (f c r).2.2 x = r x)

theorem LocF.mono {f : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass} {R R' : Finset ℤ}
    (hf : LocF f R) (hR : R ⊆ R') : LocF f R' :=
  ⟨fun c r r' hr => hf.1 c r r' fun x hx => hr x (hR hx), fun c r x hx => hf.2 c r x fun h => hx (hR h)⟩

theorem LocF.of_facLocal {f : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass} {R : Finset ℤ}
    (hf : FacLocal (m := 1) (fun _ c r => f c r) (fun _ => R)) : LocF f R :=
  ⟨fun c r r' hr => hf.1 0 c r r' hr, fun c r x hx => hf.2 0 c r x hx⟩

theorem facLocal_of_locF {m : ℕ} {fac : Fin m → ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass}
    {R : Fin m → Finset ℤ} (hf : ∀ j, LocF (fac j) (R j)) : FacLocal fac R :=
  ⟨fun j c r r' hr => (hf j).1 c r r' hr, fun j c r x hx => (hf j).2 c r x hx⟩

theorem bxor_cancel : ∀ a b c : Bool, xor a c = xor b c → a = b := by decide

theorem chargeOf_congrC (r r' : ℤ → Bool) (W A R : Finset ℤ) (hW : W ⊆ R)
    (hr : ∀ x ∈ R, r x = r' x) : chargeOf r W A = chargeOf r' W A := by
  unfold chargeOf
  exact Finset.filter_congr fun x hx => by rw [hr x (hW hx)]

theorem slotF_loc (o : Bool) (W T T' : Finset ℤ) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (inner : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (R : Finset ℤ) (hW : W ⊆ R)
    (hin : LocF inner R) : LocF (fun c r => slotF o c r W T T' inner rows) R := by
  refine ⟨fun c r r' hr => ?_, fun c r x hx => ?_⟩
  · have hc1 := chargeOf_congrC r r' W (if o then T' else T) R hW hr
    simp only [slotF]
    rw [← hc1]
    generalize chargeOf r W (if o then T' else T) = ch1
    obtain ⟨k1, k2, k3⟩ := hin.1 (if h : W.Nonempty then W.min' h else c) (flipSet r ch1)
      (flipSet r' ch1) (fun x hx => by simp only [flipSet, hr x hx])
    generalize inner (if h : W.Nonempty then W.min' h else c) (flipSet r ch1) = kC at k1 k2 k3 ⊢
    generalize inner (if h : W.Nonempty then W.min' h else c) (flipSet r' ch1) = kO at k1 k2 k3 ⊢
    have hkl : ∀ x ∈ R, kC.2.2 x = kO.2.2 x := by
      intro x hx
      have := k3 x
      have e : flipSet r ch1 x = flipSet r' ch1 x := by simp only [flipSet, hr x hx]
      rw [e] at this
      exact bxor_cancel _ _ _ this
    have hc2 := chargeOf_congrC kC.2.2 kO.2.2 W (if o then T else T') R hW hkl
    rw [← hc2]
    generalize chargeOf kC.2.2 W (if o then T else T') = ch2
    refine ⟨by rw [k1], by rw [k2], fun x => ?_⟩
    have := k3 x
    simp only [flipSet] at this ⊢
    revert this
    generalize kC.2.2 x = u
    generalize kO.2.2 x = u'
    generalize r x = v
    generalize r' x = v'
    generalize decide (x ∈ ch1) = d1
    generalize decide (x ∈ ch2) = d2
    revert u u' v v' d1 d2
    decide
  · have hx1 : ∀ r A, x ∉ chargeOf r W A := fun r A h => hx (hW (Finset.filter_subset _ _ h))
    simp only [slotF]
    have := hin.2 (if h : W.Nonempty then W.min' h else c)
      (flipSet r (chargeOf r W (if o then T' else T))) x hx
    simp only [flipSet] at this ⊢
    rw [this]
    simp [hx1]

theorem collF_loc (o : Bool) (j W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (R : Finset ℤ) (hW : W ⊆ R) (hj : j ⊆ R)
    (hin : LocF inner R) : LocF (fun c r => collF o j c r W T T' inner) R := by
  have hs := slotF_loc o W T T' (fun _ => []) inner R hW hin
  refine ⟨fun c r r' hr => ?_, fun c r x hx => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := hs.1 c (flipSet r j) (flipSet r' j)
      (fun x hx => by simp only [flipSet, hr x hx])
    beta_reduce at k1 k2 k3
    simp only [collF]
    generalize slotF o c (flipSet r j) W T T' inner (fun _ => []) = xC at k1 k2 k3 ⊢
    generalize slotF o c (flipSet r' j) W T T' inner (fun _ => []) = xO at k1 k2 k3 ⊢
    refine ⟨by rw [k1], by rw [k2], fun x => ?_⟩
    have := k3 x
    simp only [flipSet] at this ⊢
    revert this
    generalize xC.2.2 x = u
    generalize xO.2.2 x = u'
    generalize r x = v
    generalize r' x = v'
    generalize decide (x ∈ j) = d1
    revert u u' v v' d1
    decide
  · have := hs.2 c (flipSet r j) x hx
    simp only [collF, flipSet] at this ⊢
    rw [this]
    simp [show x ∉ j from fun h => hx (hj h)]

/-! ## 5. The factors of a word, named -/

section Word
variable (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
  (U : Finset ℤ) (g : Gd) (pos : List ℕ)

/-- The factors of a word in `flF3C`. -/
def facCW (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (z z' : Fin m → Config L) (as : Fin m → LEx L) :
    Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
  Fin.cases
    (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
      (tgt S0 z0' (plusAt 0))
      (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
      fun _ => [])
    (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
      ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
        (img (S k) ∪ usubF (as k))) c' r'
      (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
      (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
    j

/-- The factors of a word in `flF3`. -/
def facOW (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (z z' : Fin m → Config L) (as : Fin m → LEx L) :
    Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
  Fin.cases
    (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
      (tgt S0 z0' (plusAt 0))
      (fun c'' r'' => flF3 cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
      fun _ => [])
    (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
      ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
        (img (S k) ∪ usubF (as k))) c' r'
      (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
      (fun c'' r'' => flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
    j

theorem flF3C_word (w : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ}
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L) (c : ℤ)
    (r : ℤ → Bool) :
    flF3C cells plusAt val keep U g (.word w S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO (facCW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
            (rchWC cells U pos S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).1,
        hdrF g pos m ++ (QPBXLab.spineO (facCW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
            (rchWC cells U pos S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.1,
        (QPBXLab.spineO (facCW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
            (rchWC cells U pos S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.2) := rfl

theorem flF3_word (w : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ}
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L) (c : ℤ)
    (r : ℤ → Bool) :
    flF3 cells plusAt val keep U g (.word w S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO (facOW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
            (QPBXEncFInj.rchW U S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).1,
        hdrF g pos m ++ (QPBXLab.spineO (facOW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
            (QPBXEncFInj.rchW U S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.1,
        (QPBXLab.spineO (facOW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
            (QPBXEncFInj.rchW U S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.2) := rfl

theorem sum_topo {m : ℕ} (e : Fin (m + 1) → Fin (m + 1) → Bool) (a : Fin (m + 1) → ℤ)
    (F : Fin (m + 1) → ℕ) : ((topoF e a).map F).sum = F 0 + ∑ k : Fin m, F k.succ := by
  rw [((QPBXEncFBits.topoF_perm e a).map F).sum_eq, ← Fin.sum_univ_def, Fin.sum_univ_succ]

theorem sum_inv_aux {α : Type*} (l : List α) (f g f' g' : α → ℕ)
    (hl : ∀ k ∈ l, 2 * f k + g k = 2 * f' k + g' k) :
    2 * (l.map f).sum + (l.map g).sum = 2 * (l.map f').sum + (l.map g').sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have h1 := hl x (List.mem_cons_self ..)
      have h2 := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
      simp only [List.map_cons, List.sum_cons]
      omega

theorem word_inv (hA : FlLocalStmt) (hB : SpineReorderStmt) (h : QPT2Cat.Op → ℕ) (c0 : ℕ)
    (ν : ℤ → ℕ) (hν : ∀ d, mu h [.node d .word [] []] = c0 + ν d)
    (w : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) {m : ℕ}
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L) (c : ℤ)
    (r : ℤ → Bool)
    (ih0 : ∀ c' r', Inv h (flF3C cells plusAt val keep U g a0 (pos ++ [0]) c' r')
      (flF3 cells plusAt val keep U g a0 (pos ++ [0]) c' r')
      (ancS ν (fun _ b => reachF U b) g.side a0 (pos ++ [0]) c')
      (ancS ν (fun p b => reachC cells U b p) g.side a0 (pos ++ [0]) c'))
    (ihk : ∀ (k : Fin m) c' r', Inv h (flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c' r')
      (flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c' r')
      (ancS ν (fun _ b => reachF U b) g.side (as k) (pos ++ [k.val + 1]) c')
      (ancS ν (fun p b => reachC cells U b p) g.side (as k) (pos ++ [k.val + 1]) c')) :
    Inv h (flF3C cells plusAt val keep U g (.word w S0 z0 z0' a0 m S z z' as) pos c r)
      (flF3 cells plusAt val keep U g (.word w S0 z0 z0' a0 m S z z' as) pos c r)
      (ancS ν (fun _ b => reachF U b) g.side (.word w S0 z0 z0' a0 m S z z' as) pos c)
      (ancS ν (fun p b => reachC cells U b p) g.side (.word w S0 z0 z0' a0 m S z z' as) pos c) := by
  classical
  let anc := QPBXEncFInj.ancW c S0 a0 S as
  let sd : ℕ → Bool := fun i => g.side (pos ++ [i])
  let RC := rchWC cells U pos S0 a0 S as
  let RO := QPBXEncFInj.rchW U S0 a0 S as
  let lC := topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) RC) anc
  let lO := topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) RO) anc
  let facC := facCW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as
  let facO := facOW cells plusAt val keep U g pos S0 z0 z0' a0 S z z' as
  let AOf : Fin (m + 1) → ℤ → ℕ := fun j c' =>
    Fin.cases (ancS ν (fun _ b => reachF U b) g.side a0 (pos ++ [0]) (entry (img S0) c'))
      (fun k => ancS ν (fun _ b => reachF U b) g.side (as k) (pos ++ [k.val + 1])
        (entry (img (S k)) c')) j
  let ACf : Fin (m + 1) → ℤ → ℕ := fun j c' =>
    Fin.cases (ancS ν (fun p b => reachC cells U b p) g.side a0 (pos ++ [0]) (entry (img S0) c'))
      (fun k => ancS ν (fun p b => reachC cells U b p) g.side (as k) (pos ++ [k.val + 1])
        (entry (img (S k)) c')) j
  have hlab0 := (hA L cells plusAt val keep U g a0 (pos ++ [0])).2.2
  have hlabk := fun k : Fin m => (hA L cells plusAt val keep U g (as k) (pos ++ [k.val + 1])).2.2
  have facInv : ∀ (j : Fin (m + 1)) (c' : ℤ) (r' : ℤ → Bool),
      Inv h (facC j c' r') (facO j c' r') (AOf j c') (ACf j c') ∧
        (facC j c' r').2.2 = (facO j c' r').2.2 := by
    intro j c' r'
    refine Fin.cases ?_ (fun k => ?_) j
    · have := slotF_inv h (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        (fun c'' r'' => flF3 cells plusAt val keep U g a0 (pos ++ [0]) c'' r'') (fun _ => [])
        (ancS ν (fun _ b => reachF U b) g.side a0 (pos ++ [0]) (entry (img S0) c'))
        (ancS ν (fun p b => reachC cells U b p) g.side a0 (pos ++ [0]) (entry (img S0) c'))
        (fun r'' => ih0 _ r'') (fun r'' => hlab0 _ r'')
      exact this
    · have := collF_inv h (g.ori (pos ++ [k.val + 1]))
        ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
          (img (S k) ∪ usubF (as k))) c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
        (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
        (fun c'' r'' => flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
        (ancS ν (fun _ b => reachF U b) g.side (as k) (pos ++ [k.val + 1]) (entry (img (S k)) c'))
        (ancS ν (fun p b => reachC cells U b p) g.side (as k) (pos ++ [k.val + 1])
          (entry (img (S k)) c'))
        (fun r'' => ihk k _ r'') (fun r'' => hlabk k _ r'')
      exact this
  have lab : ∀ j c' r', (facC j c' r').2.2 = (facO j c' r').2.2 := fun j c' r' => (facInv j c' r').2
  have locC : FacLocal facC RC := by
    apply facLocal_of_locF
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · have hin := LocF.of_facLocal (hA L cells plusAt val keep U g a0 (pos ++ [0])).1
      have := slotF_loc (g.ori (pos ++ [0])) (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun _ => [])
        (fun c'' r'' => flF3C cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        (img S0 ∪ reachC cells U a0 (pos ++ [0])) Finset.subset_union_left
        (hin.mono Finset.subset_union_right)
      exact this
    · have hin := LocF.of_facLocal (hA L cells plusAt val keep U g (as k) (pos ++ [k.val + 1])).1
      have := collF_loc (g.ori (pos ++ [k.val + 1]))
        ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
          (img (S k) ∪ usubF (as k))) (img (S k)) (tgt (S k) (z k) (plusAt 0))
        (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flF3C cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
        (img (S k) ∪ reachC cells U (as k) (pos ++ [k.val + 1])) Finset.subset_union_left
        (Finset.inter_subset_right.trans (Finset.union_subset_union le_rfl
          (usubF_sub_reachC cells U (as k) (pos ++ [k.val + 1]))))
        (hin.mono Finset.subset_union_right)
      exact this
  have locO : FacLocal facO RC := by
    apply facLocal_of_locF
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · have hin := LocF.of_facLocal (hA L cells plusAt val keep U g a0 (pos ++ [0])).2.1
      have := slotF_loc (g.ori (pos ++ [0])) (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun _ => [])
        (fun c'' r'' => flF3 cells plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        (img S0 ∪ reachC cells U a0 (pos ++ [0])) Finset.subset_union_left
        (hin.mono Finset.subset_union_right)
      exact this
    · have hin := LocF.of_facLocal (hA L cells plusAt val keep U g (as k) (pos ++ [k.val + 1])).2.1
      have := collF_loc (g.ori (pos ++ [k.val + 1]))
        ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
          (img (S k) ∪ usubF (as k))) (img (S k)) (tgt (S k) (z k) (plusAt 0))
        (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
        (img (S k) ∪ reachC cells U (as k) (pos ++ [k.val + 1])) Finset.subset_union_left
        (Finset.inter_subset_right.trans (Finset.union_subset_union le_rfl
          (usubF_sub_reachC cells U (as k) (pos ++ [k.val + 1]))))
        (hin.mono Finset.subset_union_right)
      exact this
  have hnd : lC.Nodup := ((QPBXEncFBits.topoF_perm _ _).nodup_iff).2 (List.nodup_finRange _)
  have hperm : lC.Perm lO :=
    (QPBXEncFBits.topoF_perm _ _).trans (QPBXEncFBits.topoF_perm _ _).symm
  have hcon : ∀ x ∈ lC, ∀ y ∈ lC, x ≠ y → (RC x ∩ RC y).Nonempty →
      (lC.idxOf x < lC.idxOf y ↔ lO.idxOf x < lO.idxOf y) :=
    fun x _ y _ hne hc => orders_agree (fun i => g.side (pos ++ [i])) RC RO
      (fun j => rchWC_sub_rchW cells U pos S0 a0 S as j) anc x y hne hc
  obtain ⟨ρ, e1, e2, e3⟩ := hB (m + 1) facC facO RC anc lC lO r locC locO lab hnd hperm hcon
  rw [flF3C_word, flF3_word]
  intro b
  have pbC : ∀ (hd : List Flow) (t : List Flow × List Flow × (ℤ → Bool)),
      pass b (hd ++ t.1, hd ++ t.2.1, t.2.2) = hd ++ pass b t := by
    intro hd t; cases b <;> rfl
  rw [pbC, pbC, mu_append, mu_append]
  have hF : ∀ (fc : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)),
      ((fun t : Fin (m + 1) × List Flow × List Flow => mu h (if b then t.2.1 else t.2.2)) ∘
        fun k => (k, (fc k (anc k) (ρ k)).1, (fc k (anc k) (ρ k)).2.1)) =
        fun k => mu h (pass b (fc k (anc k) (ρ k))) := by
    intro fc; funext k; cases b <;> rfl
  have hsC : mu h (pass b (QPBXLab.spineO facC anc lC c r)) =
      (lC.map fun k => mu h (pass b (facC k (anc k) (ρ k)))).sum +
        (c0 * lC.length + spineNu ν anc lC c) := by
    rw [mu_spineO, e1, List.map_map, hF, spineNu_add c0 ν _ hν]
  have hsO : mu h (pass b (QPBXLab.spineO facO anc lO c r)) =
      (lC.map fun k => mu h (pass b (facO k (anc k) (ρ k)))).sum +
        (c0 * lO.length + spineNu ν anc lO c) := by
    rw [mu_spineO, List.Perm.sum_eq (e2.map (fun t : Fin (m + 1) × List Flow × List Flow =>
      mu h (if b then t.2.1 else t.2.2))), List.map_map, hF, spineNu_add c0 ν _ hν]
  have hS := sum_inv_aux lC (fun k => mu h (pass b (facC k (anc k) (ρ k))))
    (fun k => AOf k (anc k)) (fun k => mu h (pass b (facO k (anc k) (ρ k))))
    (fun k => ACf k (anc k)) (fun k _ => (facInv k (anc k) (ρ k)).1 b)
  have hAs : (lC.map fun k => AOf k (anc k)).sum =
      AOf 0 (anc 0) + ∑ k : Fin m, AOf k.succ (anc k.succ) :=
    sum_topo (QPBXEncFInj.edgeW sd RC) anc (fun k => AOf k (anc k))
  have hCs : (lC.map fun k => ACf k (anc k)).sum =
      ACf 0 (anc 0) + ∑ k : Fin m, ACf k.succ (anc k.succ) :=
    sum_topo (QPBXEncFInj.edgeW sd RC) anc (fun k => ACf k (anc k))
  have hnO : ancS ν (fun _ b => reachF U b) g.side (.word w S0 z0 z0' a0 m S z z' as) pos c =
      2 * spineNu ν anc lO c + (AOf 0 (anc 0) + ∑ k : Fin m, AOf k.succ (anc k.succ)) := by
    simp only [ancS]
    rw [add_assoc]
    rfl
  have hnC : ancS ν (fun p b => reachC cells U b p) g.side (.word w S0 z0 z0' a0 m S z z' as) pos c =
      2 * spineNu ν anc lC c + (ACf 0 (anc 0) + ∑ k : Fin m, ACf k.succ (anc k.succ)) := by
    simp only [ancS]
    rw [add_assoc]
    rfl
  have hlen : lC.length = lO.length := hperm.length_eq
  show 2 * (mu h (hdrF g pos m) + mu h (pass b (QPBXLab.spineO facC anc lC c r))) +
      ancS ν (fun _ b => reachF U b) g.side (.word w S0 z0 z0' a0 m S z z' as) pos c =
    2 * (mu h (hdrF g pos m) + mu h (pass b (QPBXLab.spineO facO anc lO c r))) +
      ancS ν (fun p b => reachC cells U b p) g.side (.word w S0 z0 z0' a0 m S z z' as) pos c
  rw [hsC, hsO, hnO, hnC]
  rw [hAs, hCs] at hS
  rw [hlen]
  omega

/-- **The main structural lemma**: along every subterm, `flF3C` and `flF3` have the same measure
in both passes, up to the anchor moves. -/
theorem inv_main (hA : FlLocalStmt) (hB : SpineReorderStmt) (h : QPT2Cat.Op → ℕ) (c0 : ℕ)
    (ν : ℤ → ℕ) (hν : ∀ d, mu h [.node d .word [] []] = c0 + ν d) :
    ∀ (a : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      Inv h (flF3C cells plusAt val keep U g a pos c r) (flF3 cells plusAt val keep U g a pos c r)
        (ancS ν (fun _ b => reachF U b) g.side a pos c)
        (ancS ν (fun p b => reachC cells U b p) g.side a pos c)
  | .opq e, pos, c, r => by
      intro b
      simp only [flF3C, flF3, ancS]
  | .un k S z z' a, pos, c, r => by
      have ih := fun c' r' => inv_main hA hB h c0 ν hν a (pos ++ [0]) c' r'
      have hl := (hA L cells plusAt val keep U g a (pos ++ [0])).2.2
      exact (unF3_inv h k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r
        (fun r0 => slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
          (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF3C cells plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z'))
        (fun r0 => slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
          (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z'))
        (ancS ν (fun _ b => reachF U b) g.side a (pos ++ [0]) (entry (img S) c))
        (ancS ν (fun p b => reachC cells U b p) g.side a (pos ++ [0]) (entry (img S) c))
        (fun r0 => (slotF_inv h (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
          (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF3C cells plusAt val keep U g a (pos ++ [0]) c' r')
          (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z') _ _ (fun r'' => ih _ r'') (fun r'' => hl _ r'')).1)
        (fun r0 => (slotF_inv h (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
          (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF3C cells plusAt val keep U g a (pos ++ [0]) c' r')
          (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z') _ _ (fun r'' => ih _ r'') (fun r'' => hl _ r'')).2)).1
  | .word w S0 z0 z0' a0 m S z z' as, pos, c, r =>
      word_inv cells plusAt val keep U g pos hA hB h c0 ν hν w S0 z0 z0' a0 S z z' as c r
        (fun c' r' => inv_main hA hB h c0 ν hν a0 (pos ++ [0]) c' r')
        (fun k c' r' => inv_main hA hB h c0 ν hν (as k) (pos ++ [k.val + 1]) c' r')

end Word

/-! ## 6. The frozen statements -/

theorem mu_node_word_zero : ∀ d : ℤ, mu wlen [.node d .word [] []] = 0 + 0 := by
  intro d
  simp [mu, compileL, QPT2Code.compile, Kind.pre, Kind.post, rowOps, wlen]

theorem mu_node_word_one (d : ℤ) :
    mu (fun _ => 1) [.node d .word [] []] = mu (fun _ => 1) [.node 0 .word [] []] + 0 := by
  simp [mu, compileL, QPT2Code.compile, Kind.pre, Kind.post, rowOps]

theorem mu_node_word_bits : ∀ d : ℤ,
    mu fbits [.node d .word [] []] = 0 + nbits d.natAbs := by
  intro d
  simp [mu, compileL, QPT2Code.compile, Kind.pre, Kind.post, rowOps, fbits]

theorem mu_wordRev (h : QPT2Cat.Op → ℕ) (d : ℤ) (A B : List Flow) :
    mu h [.node d .word (A ++ QPBXLab.revL B) []] =
      mu h A + mu h B + mu h [.node d .word [] []] := by
  rw [mu_node, mu_append, mu_revL]

theorem compile_len_eq (f : Flow) : (compile f).length = mu (fun _ => 1) [f] := by
  simp [mu, compileL]

theorem compile_bits_eq (f : Flow) : ((compile f).map fbits).sum = mu fbits [f] := by
  simp [mu, compileL]

/-- **W2-C: the window is unchanged**, along every guide. -/
theorem costEq (hA : FlLocalStmt) (hB : SpineReorderStmt) : CostEqStmt := by
  intro L cells plusAt val keep q τ g
  have h1 := inv_main cells plusAt val keep (usubF τ) g hA hB wlen 0 (fun _ => 0)
    mu_node_word_zero τ [] q (fun _ => false) true
  rw [ancS_zero, ancS_zero] at h1
  simp only [pass, ite_true] at h1
  unfold costF3C costF3
  show mu wlen _ = mu wlen _
  omega

/-- **W2-C: the operations are unchanged and the bits change by the anchor moves only.** -/
theorem bitsCEq (hA : FlLocalStmt) (hB : SpineReorderStmt) : BitsCEqStmt := by
  intro L cells plusAt val keep q piv τ
  have hg := gOpt3C_eq (costEq hA hB) cells plusAt val keep q τ
  have hl := fun b => inv_main cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) hA hB
    (fun _ => 1) (mu (fun _ => 1) [.node 0 .word [] []]) (fun _ => 0) mu_node_word_one τ [] q
    (fun _ => false) b
  have hb := fun b => inv_main cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) hA hB
    fbits 0 (fun d => nbits d.natAbs) mu_node_word_bits τ [] q (fun _ => false) b
  rw [ancS_zero, ancS_zero] at hl
  rw [ancS_bits, ancS_bits] at hb
  have hl1 := hl true
  have hl2 := hl false
  have hb1 := hb true
  have hb2 := hb false
  simp only [pass, ite_true, Bool.false_eq_true, ite_false] at hl1 hl2 hb1 hb2
  simp only [toTermF3C, toTermF3, hg, compile_len_eq, compile_bits_eq]
  simp only [mu_wordRev]
  constructor <;> omega

end QREBRotCW2
