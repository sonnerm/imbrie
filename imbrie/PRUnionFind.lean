import Mathlib.Data.Int.Notation

/-! # PR: interval gap and hull-length arithmetic (`fixgeom:certificate-replay`, 2430, 2632–2638) -/

namespace PR

/-- Number of sites strictly between two intervals (zero if they meet). -/
def gapI (l₁ h₁ l₂ h₂ : ℤ) : ℤ := max 0 (max (l₂ - h₁ - 1) (l₁ - h₂ - 1))

/-- Enlarging the children cannot increase the gap (2632–2636). -/
theorem gapI_anti {l₁ h₁ l₂ h₂ l₁' h₁' l₂' h₂' : ℤ} (h1 : l₁' ≤ l₁) (h2 : h₁ ≤ h₁')
    (h3 : l₂' ≤ l₂) (h4 : h₂ ≤ h₂') (hI : l₁ ≤ h₁) (hJ : l₂ ≤ h₂) :
    gapI l₁' h₁' l₂' h₂' ≤ gapI l₁ h₁ l₂ h₂ := by
  unfold gapI; omega

/-- The hull length is at most the two lengths plus the gap (2430, 2637–2638). -/
theorem hull_len_le {l₁ h₁ l₂ h₂ : ℤ} (hI : l₁ ≤ h₁) (hJ : l₂ ≤ h₂) :
    max h₁ h₂ - min l₁ l₂ + 1 ≤ (h₁ - l₁ + 1) + (h₂ - l₂ + 1) + gapI l₁ h₁ l₂ h₂ := by
  unfold gapI; omega

end PR
