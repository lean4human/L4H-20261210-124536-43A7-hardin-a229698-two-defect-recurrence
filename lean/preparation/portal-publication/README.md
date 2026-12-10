# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229698 recurrence for five-row two-defect colourings

## Original statement

    For each integer $n\ge 1$, let $a(n)$ count the colourings of a $5\times n$ array by $0,1,2$ with exactly two monochromatic bonds. Number the rows and columns from zero. The bonds join $(i,j)$ to $(i,j+1)$ and $(i,j+1)$ to $(i+1,j)$ whenever both cells are in the array. Read the cells in row-major order, with rank $in+j$. Each occurrence of a colour must be preceded by an occurrence of every smaller colour. A colour may be unused.
    
    Does the empirical recurrence in OEIS A229698 hold for every integer $n\ge 28$?
    
    $$
    \begin{aligned}
    a(n)&=48a(n-1) - 960a(n-2) + 10468a(n-3) - 68685a(n-4) \\
    &\quad {} + 282276a(n-5) - 718624a(n-6) + 997536a(n-7) - 166467a(n-8) \\
    &\quad {} - 2005784a(n-9) + 3520224a(n-10) - 1956780a(n-11) - 1660207a(n-12) \\
    &\quad {} + 3547332a(n-13) - 2236608a(n-14) - 28632a(n-15) + 1014720a(n-16) \\
    &\quad {} - 774528a(n-17) + 307392a(n-18) - 71424a(n-19) + 9216a(n-20) \\
    &\quad {} - 512a(n-21) .
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229698, NAME, OFFSET and FORMULA. The entry’s AUTHOR line is dated 27 September 2013.

## Definitions and assumptions

    The bonds have open boundaries. A bond is monochromatic if its endpoint colours agree. The recurrence is an equality in $\mathbb{Z}$, using the natural counts as integers.
