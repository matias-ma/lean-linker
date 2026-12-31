#import <Cocoa/Cocoa.h>
#import <WebKit/WebKit.h>

@interface ReaderApp : NSObject <NSApplicationDelegate, NSWindowDelegate, WKUIDelegate>
@property(strong) NSWindow *window;
@property(strong) NSMutableSet<NSWindow *> *pdfWindows;
@property(strong) WKWebView *reader;
@property(strong) NSTask *server;
@property(strong) NSPipe *output;
@end

@implementation ReaderApp
- (void)showError:(NSString *)message {
    NSAlert *alert = [NSAlert new];
    alert.messageText = @"lean linker could not open the reader";
    alert.informativeText = message;
    [alert runModal];
    [NSApp terminate:nil];
}

- (NSWindow *)windowForView:(NSView *)view title:(NSString *)title {
    NSWindow *window = [[NSWindow alloc] initWithContentRect:NSMakeRect(0, 0, 1320, 820)
        styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable | NSWindowStyleMaskResizable | NSWindowStyleMaskMiniaturizable
        backing:NSBackingStoreBuffered defer:NO];
    window.releasedWhenClosed = NO;
    window.title = title;
    window.minSize = NSMakeSize(850, 500);
    window.contentView = view;
    [window center];
    [window makeKeyAndOrderFront:nil];
    return window;
}

- (void)applicationDidFinishLaunching:(NSNotification *)note {
    self.reader = [[WKWebView alloc] initWithFrame:NSZeroRect];
    self.reader.UIDelegate = self;
    self.window = [self windowForView:self.reader title:@"lean linker"];
    self.pdfWindows = [NSMutableSet set];
    [NSApp activateIgnoringOtherApps:YES];
    [self.reader loadHTMLString:@"<body style='background:#101110;color:white;font:14px Menlo;padding:25px'>Opening manuscript…</body>" baseURL:nil];

    NSString *project = NSBundle.mainBundle.bundlePath.stringByDeletingLastPathComponent;
    if (![NSFileManager.defaultManager fileExistsAtPath:[project stringByAppendingPathComponent:@"app.py"]]) {
        [self showError:@"Keep the app beside app.py in the Lean Linker folder."];
        return;
    }
    self.server = [NSTask new];
    self.server.currentDirectoryURL = [NSURL fileURLWithPath:project];
    self.server.executableURL = [NSURL fileURLWithPath:@"/usr/bin/env"];
    self.server.arguments = @[@"python3", @"app.py", @"0"];
    NSMutableDictionary *env = NSProcessInfo.processInfo.environment.mutableCopy;
    env[@"PATH"] = [NSString stringWithFormat:@"%@/.elan/bin:/opt/homebrew/bin:/usr/local/bin:%@", NSHomeDirectory(), env[@"PATH"]];
    self.server.environment = env;
    self.output = [NSPipe pipe];
    self.server.standardOutput = self.output;
    self.server.standardError = [NSFileHandle fileHandleWithNullDevice];
    NSError *error;
    if (![self.server launchAndReturnError:&error]) { [self showError:error.localizedDescription]; return; }
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
        NSData *data = [self.output.fileHandleForReading availableData];
        NSString *line = [[[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding]
                           stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceAndNewlineCharacterSet];
        NSString *prefix = @"lean linker   http://127.0.0.1:";
        dispatch_async(dispatch_get_main_queue(), ^{
            if (![line hasPrefix:prefix]) { [self showError:@"Run python3 app.py --check in the Lean Linker folder to see what went wrong."]; return; }
            NSURL *url = [NSURL URLWithString:[line substringFromIndex:@"lean linker   ".length]];
            [self.reader loadRequest:[NSURLRequest requestWithURL:url]];
        });
    });
}

- (WKWebView *)webView:(WKWebView *)view createWebViewWithConfiguration:(WKWebViewConfiguration *)config
   forNavigationAction:(WKNavigationAction *)action windowFeatures:(WKWindowFeatures *)features {
    WKWebView *pdf = [[WKWebView alloc] initWithFrame:NSZeroRect configuration:config];
    NSWindow *window = [self windowForView:pdf title:@"lean linker — Original PDF"];
    [self.pdfWindows addObject:window];
    window.delegate = self;
    return pdf;
}
- (void)windowWillClose:(NSNotification *)notification {
    [self.pdfWindows removeObject:notification.object];
}
- (BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication *)app { return YES; }
- (void)applicationWillTerminate:(NSNotification *)note {
    if (self.server.running) [self.server terminate];
}
@end

int main(void) {
    @autoreleasepool {
        NSApplication *app = [NSApplication sharedApplication];
        [app setActivationPolicy:NSApplicationActivationPolicyRegular];
        NSMenu *menu = [NSMenu new];
        app.mainMenu = menu;
        NSArray *menus = @[@"lean linker", @"Edit", @"Window"];
        for (NSString *name in menus) {
            NSMenuItem *item = [menu addItemWithTitle:name action:nil keyEquivalent:@""];
            item.submenu = [[NSMenu alloc] initWithTitle:name];
            if ([name isEqual:@"Edit"]) {
                [item.submenu addItemWithTitle:@"Copy" action:@selector(copy:) keyEquivalent:@"c"];
                [item.submenu addItemWithTitle:@"Select All" action:@selector(selectAll:) keyEquivalent:@"a"];
            } else if ([name isEqual:@"Window"]) {
                [item.submenu addItemWithTitle:@"Minimize" action:@selector(performMiniaturize:) keyEquivalent:@"m"];
                [item.submenu addItemWithTitle:@"Close" action:@selector(performClose:) keyEquivalent:@"w"];
                app.windowsMenu = item.submenu;
            } else {
                [item.submenu addItemWithTitle:@"Quit lean linker" action:@selector(terminate:) keyEquivalent:@"q"];
            }
        }
        ReaderApp *delegate = [ReaderApp new];
        app.delegate = delegate;
        [app run];
        (void)delegate;
    }
    return 0;
}
