# 1 "subset/return-call-void.c"
void log_msg(unsigned char *msg) { }
void notify(unsigned char *msg) { return log_msg(msg); }
