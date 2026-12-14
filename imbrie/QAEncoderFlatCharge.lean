import imbrie.QAEncoderFlatSide

/-! Split the actual two-sided rotation fields into first leaders and
internal displacements. Both sides share the same majorants. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Flat.Tariff

variable {L m : ℕ}

private theorem disj {p q : List ℕ} {k l : ℕ} (h : k ≠ l)
    (hk : p ++ [k] <+: q) (hl : p ++ [l] <+: q) : False := by
  have he := (List.prefix_of_prefix_length_le hk hl
    (by simp only [List.length_append,List.length_singleton,le_refl])).eq_of_length
    (by simp only [List.length_append,List.length_singleton])
  exact h (by simpa only [List.append_cancel_left_eq,List.cons.injEq,and_true] using he)

private theorem branch (pay : List ℕ → ℝ) (a : QPBXT.LEx L) (as : Fin m → QPBXT.LEx L)
    (p : List ℕ) (cc : ℝ) (S₀ z₀ z₀' S z z') :
    ∑ q ∈ QR3P.ply_conjPos (.word cc S₀ z₀ z₀' a m S z z' as) p, pay q =
      (∑ q ∈ QR3P.ply_conjPos a (p ++ [0]), pay q) +
      ∑ i, ∑ q ∈ QR3P.ply_conjPos (as i) (p ++ [i.val+1]), pay q := by
  rw [QR3P.ply_conjPos,sum_union,sum_biUnion]
  · intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro q hq hr
    exact disj (show i.val+1 ≠ j.val+1 from fun e => hij (Fin.ext (by omega)))
      (QR3P.ply_conjPos_prefix _ _ _ hq) (QR3P.ply_conjPos_prefix _ _ _ hr)
  · rw [disjoint_left]
    intro q hq hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact disj (show 0 ≠ i.val+1 from by omega)
      (QR3P.ply_conjPos_prefix _ _ _ hq) (QR3P.ply_conjPos_prefix _ _ _ hi)

private theorem unary (pay : List ℕ → ℝ) (a : QPBXT.LEx L) (p : List ℕ)
    (T : Op L) (S z z') :
    ∑ q ∈ QR3P.ply_conjPos (.un (.conj T) S z z' a) p, pay q =
      pay p + ∑ q ∈ QR3P.ply_conjPos a (p ++ [0]), pay q := by
  simp only [QR3P.ply_conjPos]
  rw [sum_union,sum_singleton]
  rw [disjoint_singleton_left]
  intro hp
  have := (QR3P.ply_conjPos_prefix _ _ _ hp).length_le
  simp only [List.length_append,List.length_singleton] at this
  omega

private theorem word_eq (wt : ℤ → Finset ℤ → Finset ℤ → ℕ) (plusAt : ℕ → Config L)
    (v : QPT2Cat.KRow → ℝ) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool) (U : Finset ℤ)
    (g : QPBXEncF.Gd) (cc : ℝ) (S₀ z₀ z₀') (a : QPBXT.LEx L) (S z z') (as : Fin m → QPBXT.LEx L)
    (p : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    let A := QPBXEncFInj.ancW c S₀ a S as
    QREBRot.rotR wt plusAt v keep U g (.word cc S₀ z₀ z₀' a m S z z' as) p c r =
    QREBRot.rotR wt plusAt v keep U g a (p ++ [0]) (QPCodex.ShellAddress.entry (QPBXT.img S₀) (A 0))
        (fun _ => false) +
      ∑ i, QREBRot.rotR wt plusAt v keep U g (as i) (p ++ [i.val+1])
        (QPCodex.ShellAddress.entry (QPBXT.img (S i)) (A i.succ)) (fun _ => false) := by
  intro A
  rw [QREBRotC.rotR_word_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => ([],[],fun _ => false))
    _ (List.Perm.refl _)]
  rw [QREBRotC.spineRot_sum _ _ _ (QREBRotC.pfacR_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _),
    ← Fin.sum_univ_def,Fin.sum_univ_succ]
  simp only [QREBRotC.pfacR,Fin.cases_zero,Fin.cases_succ]
  exact congrArg₂ (· + ·) (QREBRotC.rotR_indep _ _ _ _ _ _ _ _ _ _ _)
    (sum_congr rfl fun _ _ => QREBRotC.rotR_indep _ _ _ _ _ _ _ _ _ _ _)

theorem charge {f : Meter.Frame L} {pay : List ℕ → ℝ} (h : Paid f pay)
    (plusAt : ℕ → Config L) (v : QPT2Cat.KRow → ℝ) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool)
    (g : QPBXEncF.Gd) :
    ∀ (a : QPBXT.LEx L) (p : List ℕ) (c : ℤ) (r : ℤ → Bool), QPBXEncG.atP f.root p = some a →
    (QREBRot.rotR (fun c A D => QPBXFlowBits.bitsL (QREBRot.chainP c A D)) plusAt v keep f.U
      (QPCodex.CellRule.restrictGuide f.cells f.U f.root g) a p c r : ℝ) ≤
      2 * ((Meter.heads f a p c : ℝ) + ∑ q ∈ QR3P.ply_conjPos a p, pay q)
  | .opq _, _, _, _, _ => by
    simp only [QREBRot.rotR,Meter.heads,QR3P.ply_conjPos,CharP.cast_eq_zero,sum_empty,add_zero,
      mul_zero,le_refl]
  | .un k S z z' a, p, c, r, hp => by
    have hh := fun r' => charge h plusAt v keep g a (p ++ [0])
      (QPCodex.ShellAddress.entry (QPBXT.img S) c) r'
      (by rw [QPBXEncG.atP_append p _ _ [0] hp]; simp only [QPBXEncG.atP])
    cases k with
    | conj T =>
      rw [unary]
      simp only [QREBRot.rotR,Meter.heads,Nat.cast_add]
      have hi := h.masked hp c (g.chI p)
      have ho := h.masked hp c (g.chO p)
      refine le_trans (add_le_add (add_le_add hi ho) (hh _)) ?_
      exact le_of_eq (by ring)
    | _ =>
      simp only [QREBRot.rotR,Meter.heads,Nat.zero_add,QR3P.ply_conjPos,empty_union]
      exact hh _
  | .word cc S₀ z₀ z₀' a m S z z' as, p, c, r, hp => by
    rw [word_eq,branch]
    let A := QPBXEncFInj.ancW c S₀ a S as
    have h₀ := charge h plusAt v keep g a (p ++ [0])
      (QPCodex.ShellAddress.entry (QPBXT.img S₀) (A 0)) (fun _ => false)
      (by rw [QPBXEncG.atP_append p _ _ [0] hp]; simp only [QPBXEncG.atP])
    have h₁ := sum_le_sum (s := @univ (Fin m) _) fun i _ => charge h plusAt v keep g (as i)
      (p ++ [i.val+1]) (QPCodex.ShellAddress.entry (QPBXT.img (S i)) (A i.succ)) (fun _ => false)
      (by rw [QPBXEncG.atP_append p _ _ [i.val+1] hp]; simp only [QPBXEncG.atP,i.isLt,↓reduceDIte,Fin.eta])
    rw [Nat.cast_add,Nat.cast_sum]
    refine le_trans (add_le_add h₀ h₁) ?_
    simp only [Meter.heads,Nat.cast_add,Nat.cast_sum,← mul_sum,sum_add_distrib,A]
    exact le_of_eq (by ring)

end QAEncoder.Flat.Tariff
