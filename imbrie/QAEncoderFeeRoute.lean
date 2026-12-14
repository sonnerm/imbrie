import imbrie.QAEncoderAge
import imbrie.QAEncoderFeeSupport
import imbrie.QAEncoderIntervals
import imbrie.QAEncoderLocate
import imbrie.QPBXTermsC

/-! # Local certificates at the actual positions of labelled factors -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPBXTC

namespace QAEncoder.Fees
open Launch Age
variable {L k m n : ℕ} {f : Frame L} {p : Path} {a : CLEx L} {cut : QPBXM.Note L → Bool}
variable {R R' : Path → Prop} {e : CEx L}

def Routed (f : Frame L) (cut : QPBXM.Note L → Bool) (k : ℕ) (e : CEx L)
    (M : Path → CLEx L → Prop) : Prop :=
  ∀ a ∈ labelingsC (stdPlanC cut) e, ∀ p,
    atC f.τ p = some a → Thread.Slots a → High f.τ p k → M p a

def Due (f : Frame L) (cut : QPBXM.Note L → Bool) (k : ℕ) (R : Path → Prop) (e : CEx L) (m : ℕ) :=
  Routed f cut k e fun p a => R p → Certificate f k p a (1400 * m)

abbrev Free (_ : Path) := True

def Normal (f : Frame L) (cut : QPBXM.Note L → Bool) (k : ℕ) (R : Path → Prop) (e : CEx L)
    (m : ℕ) :=
  Routed f cut k e fun p a => R p → Principal f k p a (1400 * m)

theorem Due.weaken (h : Due f cut k R e m) {s : ℕ} (hs : k ≤ s) (hm : m ≤ n)
    (hr : ∀ p, R' p → R p) : Due f cut s R' e n :=
  fun a ha p ht h₁ hh h₂ => (h a ha p ht h₁ (hh.mono hs) (hr p h₂)).weaken hs
    (Nat.mul_le_mul_left _ hm)

theorem Due.hidden (h : labelingsC (stdPlanC cut) e = [.opq e]) :
    Due f cut k R e m := by
  intro a ha p _ _ _ _
  rw [h,List.mem_singleton] at ha
  subst a
  exact opaque_cert _ _ _ _ _

theorem Due.tag {d : QPBXM.Note L} (h : Due f cut k R e m)
    (hd : ∀ p, R p → R (p ++ [0])) : Due f cut k R (.note d e) m := by
  intro a ha p ht hs hh hr
  rw [labelingsC] at ha
  split at ha
  · obtain rfl := List.mem_singleton.mp ha
    exact opaque_cert _ _ _ _ _
  · obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    exact unary_cert (h b hb _ (by rw [atC_append _ _ _ ht,atC,atC_nil]) hs.2 hh.zero (hd p hr))
      (fun _ hn => (hn True.intro).elim)

theorem Due.rotate {V : MBL.Op L} (h : Due f cut k R e m) (hj : k < f.j)
    (hv : QPBXEncF.ndS V ⊆ QPBXT.img (f.N k))
    (hr : ∀ p, High f.τ p (k+1) → R' p → R (p ++ [0])) : Due f cut (k+1) R' (.conj V e) m := by
  intro a ha p ht hs hh h₁
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  refine Certificate.weaken (s := k+1) (k := k) ?_ (Nat.le_succ _) le_rfl
  refine unary_cert (h b hb _ (by rw [atC_append _ _ _ ht,atC,atC_nil]) hs.2
    (hh.zero.mono (Nat.le_succ _)) (hr p hh h₁)) ?_
  intro x hn
  have hx : (x.val : ℤ) ∈ QPBXEncF.ndS V := by exact of_not_not hn
  obtain ⟨y,hy,he⟩ := QPBXBitsGeo.mem_img'.mp (hv hx)
  exact ⟨k,le_rfl,hj,hh,(show y = x from Fin.ext (by exact_mod_cast he)) ▸ hy⟩

theorem Due.pinch (h : Due f cut k Free e m) : Due f cut k Free (.pinch e) m := by
  intro a ha p ht hs hh _
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact unary_cert (h b hb _ (by rw [atC_append _ _ _ ht,atC,atC_nil]) hs.2 hh.zero True.intro)
    (fun _ hn => (hn True.intro).elim)

theorem Due.offd (h : Due f cut k Free e m) : Due f cut k Free (.offd e) m := by
  intro a ha p ht hs hh _
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact unary_cert (h b hb _ (by rw [atC_append _ _ _ ht,atC,atC_nil]) hs.2 hh.zero True.intro)
    (fun _ hn => (hn True.intro).elim)

def Payroll (f : Frame L) (cut : QPBXM.Note L → Bool) (k : ℕ) (e : CEx L) (m : ℕ) :=
  Routed f cut k e fun p a => Factor f k p a (1400 * m)

theorem word_due {c : ℝ} {sh : Fin n → CEx L} {M : Fin n → ℕ}
    (h : Normal f cut k R e m) (hr : ∀ p, R' p → R (p ++ [0]))
    (hs : ∀ i, Payroll f cut k (sh i) (M i)) :
    Due f cut k R' (.word c e n sh) (m + ∑ i, M i) := by
  intro τ hτ p ht hy hh h₁
  obtain ⟨_,a,_,_,as,_,ha,_,has,rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
  rw [Nat.mul_add,Finset.mul_sum]
  refine word_cert (h a ha _ (by rw [atC_append _ _ _ ht,atC,atC_nil]) hy.2.1 hh.zero
    (hr p h₁)).factor ?_
  intro i
  exact hs i _ (has i) _ (by simp only [atC_append _ _ _ ht,atC,i.isLt,↓reduceDIte,atC_nil])
    (hy.2.2 i).2.2 (hh.restrict _ (by rw [owner,ht]))

theorem shell_payroll {σ : QPBXT.SInfo L} {c κ nums} {as : Fin n → CEx L} {M : Fin n → ℕ}
    (h : Normal f cut k Free e m) (hσ : σ.clock = k)
    (hs : ∀ i, Routed f cut k (as i) fun p a =>
      Before f.τ p k → Connector f k p a (1400 * M i)) :
    Payroll f cut k (.shell σ c κ e n nums as) (m + ∑ i, M i) := by
  intro τ hτ p ht hy hh
  obtain ⟨_,a,_,_,bs,_,ha,_,has,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
  rw [Nat.mul_add,Finset.mul_sum]
  refine shell_factor (h a ha _ (by rw [atC_append _ _ _ ht,atC,atC_nil]) hy.2.1 hh.principal
    True.intro) ?_
  intro i
  have ho : owner f.τ p = some k := by rw [owner,ht,← hσ]
  obtain ⟨hh,he⟩ := hh.own ho i.val
  exact hs i _ (has i) _ (by simp only [atC_append _ _ _ ht,atC,i.isLt,↓reduceDIte,atC_nil])
    (hy.2.2 i).2.2 hh he

end QAEncoder.Fees
