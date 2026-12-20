# 1 "subset/return-call-string.c"
void log_msg(unsigned char *msg) { }
void notify(void) { return log_msg("hi"); }
