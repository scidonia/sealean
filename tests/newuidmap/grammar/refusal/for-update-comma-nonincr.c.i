# 1 "refusal/for-update-comma-nonincr.c"
void f(int i, int j, int n) { for (i = 0; i < n; i++, j = 1) { } }
